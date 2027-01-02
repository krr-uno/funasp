"""
Generation of the statements appended to each program part.

For every intensional function ``f/n`` collected during rewriting, a constraint

    :- MDF_f(X0,...,Xn-1), 1 < #count{ V : Ff(X0,...,Xn-1,V) }.

is appended, enforcing that ``f`` takes at most one value per argument tuple. The
auxiliary atoms cover the function terms that the program part may assign (see
``assigned_terms.py``). If these atoms are missing or incomplete, the constraint contains
``Ff(X0,...,Xn-1,_)`` instead. This is the case for functions that are declared in the
context but not assigned, and if an earlier program derives the atoms from those of a
function that is now assigned again.

A constraint only takes effect if the program part it belongs to is grounded, and
then it covers the atoms known at that point. Hence, every program part gets the
constraints of the functions that it assigns, with its own auxiliary atoms. The same
holds for the statements that show assignments (see ``show_assignments.py``). A program
may name the parameters of a part differently in each ``#program`` directive. Hence,
a directive with the right names precedes the generated statements.
"""

from collections.abc import Collection, Mapping, Sequence

from clingo_funasp import ast
from clingo_funasp.symbol import Number

from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.program_parts import Part, ProgramParts
from funasp.ast._rewritings.show_assignments import (
    hide_atoms,
    show_assignment,
)
from funasp.ast._rewritings.types import SymbolSignature
from funasp.util.ast import (
    create_body_literal,
    create_literal,
    generated_location,
    parameter_terms,
)

#: Rewritten statements with the names of the program parameters that they use.
PartStatements = tuple[Sequence[str], Sequence[ast.statements.Statement]]


def _functional_constraint(
    context: RewriteContext,
    function: SymbolSignature,
    auxiliary: str | None = None,
    parameters: Sequence[str] = (),
) -> ast.statements.StatementRule:
    """
    Generate a functional constraint for a single intensional function.

    Args:
        context (RewriteContext): The rewrite context.
        function (SymbolSignature): The intensional function to generate the constraint for.
        auxiliary (str | None): The auxiliary predicate for the terms that are assigned.
        parameters (Sequence[str]): The parameters of the program part.

    Returns:
        ast.AST: The functional constraint as an AST node.
    """
    library = context.lib.library
    location = generated_location(library)
    anonymous_variable = ast.terms.TermVariable(library, location, "_", anonymous=True)
    return_variable = ast.terms.TermVariable(library, location, "V")
    arguments: list[ast.terms.Term] = [
        ast.terms.TermVariable(library, location, f"X{i}")
        for i in range(function.arity)
    ]
    name = f"{context.prefix_function}{function.name}"

    def atom(name: str, arguments: Sequence[ast.terms.Term]) -> ast.terms.TermFunction:
        entry = ast.terms.ArgumentTuple(library, arguments)
        return ast.terms.TermFunction(library, location, name, [entry])

    if auxiliary is None:
        binding = atom(name, [*arguments, anonymous_variable])
    else:
        terms = parameter_terms(library, location, parameters)
        binding = atom(auxiliary, [*arguments, *terms])
    lit1 = create_body_literal(library, binding)
    lit2 = create_literal(library, atom(name, [*arguments, return_variable]))
    agg = ast.body.BodyAggregate(
        library,
        location,
        ast.literals.Sign.NoSign,
        ast.literals.LeftGuard(
            library,
            ast.terms.TermSymbolic(library, location, Number(library, 1)),
            ast.literals.Relation.Less,
        ),
        ast.aggregates.AggregateFunction.Count,
        [
            ast.body.BodyAggregateElement(library, location, [return_variable], [lit2]),
        ],
        None,
    )
    head = ast.head.HeadSimpleLiteral(
        library,
        ast.literals.LiteralBoolean(library, location, ast.literals.Sign.NoSign, False),
    )
    return ast.statements.StatementRule(library, location, head, [lit1, agg])


def _projected_functions(
    context: RewriteContext, program: ProgramParts
) -> dict[Part, set[SymbolSignature]]:
    """
    Return the functions whose constraints cannot rely on auxiliary atoms.

    They are returned for each part that gets a statement, in order.
    """
    parts = dict(program.parts)
    projected: dict[Part, set[SymbolSignature]] = {
        part: set() for part in parts.values()
    }
    # Functions declared in the context but not assigned belong to ``base``.
    projected[parts["base", 0]] |= (
        context.constrained_functions - program.assigned_functions
    )
    # If a function of an earlier program is assigned again, the auxiliary atoms
    # that this program derives from those of the function are incomplete.
    reassigned = context.declared_functions & program.assigned_functions
    for function, name, parameters in context.all_dependents(reassigned):
        part = parts.setdefault((name, len(parameters)), Part(name, parameters))
        projected.setdefault(part, set()).add(function)
    return projected


def part_statements(
    context: RewriteContext,
    program: ProgramParts,
    definedness: Mapping[Part, Sequence[PartStatements]],
    shown: Collection[SymbolSignature] = (),
) -> list[ast.statements.Statement]:
    """
    Generate the statements to append to the program.

    These are the uniqueness constraints, the given statements on the ``definedness`` of
    functions, and the ones that show the assignments of the functions in ``shown``.

    A ``#program`` directive precedes the statements of each part other than
    the one in which the program ends.
    """
    library = context.lib.library
    location = generated_location(library)
    result: list[ast.statements.Statement] = [
        hide_atoms(
            library,
            location,
            f"{context.prefix_function}{function.name}",
            function.arity + 1,
        )
        for function in sorted(shown)
    ]
    if context.show_assignments:
        result.extend(
            hide_atoms(library, location, name, arity)
            for name, arity in context.auxiliary_predicates
        )
    last = program.sections[-1]
    current = (last.part.name, last.parameters)

    def enter(part: Part, parameters: Sequence[str]) -> None:
        """Continue in the part, with the given names of its parameters."""
        nonlocal current
        if current != (part.name, tuple(parameters)):
            current = (part.name, tuple(parameters))
            result.append(
                ast.statements.StatementProgram(
                    library, location, part.name, parameters
                )
            )

    for part, projected in _projected_functions(context, program).items():
        if not part.predicates and not projected:
            continue
        enter(part, part.parameters)
        result.extend(
            _functional_constraint(context, function, name, part.parameters)
            for function, name in sorted(part.predicates.items())
        )
        result.extend(
            _functional_constraint(context, function) for function in sorted(projected)
        )
        for parameters, statements in definedness.get(part, ()):
            enter(part, parameters)
            result.extend(statements)
        enter(part, part.parameters)
        result.extend(
            show_assignment(context, location, function)
            for function in sorted(
                (part.predicates.keys() | projected).intersection(shown)
            )
        )
    return result
