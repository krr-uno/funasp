"""
Generation of uniqueness constraints.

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

from dataclasses import dataclass, field, replace
from typing import Callable, Collection, Iterable, Mapping, Sequence

from clingo_funasp import ast
from clingo_funasp.core import Library, Location, Position
from clingo_funasp.symbol import Number

from funasp.ast import Statement
from funasp.ast._rewritings.assigned_terms import (
    Guarantee,
    parameter_terms,
    term_signature,
)
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.show_assignments import (
    hide_atoms,
    show_assignment,
)
from funasp.ast._rewritings.types import Dependent, SymbolSignature
from funasp.core import maybe_defined_name, surely_defined_name
from funasp.util.ast import create_body_literal, create_literal, make_equation


def _location(library: Library) -> Location:
    """Return the location of the generated statements."""
    position = Position(library, "<functional>", 0, 0)
    return Location(position, position)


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
    location = _location(library)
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
        terms = parameter_terms(context, location, parameters)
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


def _guarantee_rule(
    context: RewriteContext,
    guarantee: Guarantee,
    names: Mapping[SymbolSignature, str],
) -> ast.statements.StatementRule:
    """
    Generate a rule like ``SDF_f(X) :- Body.``

    If the value consists of other functions, as in ``f(X) := g(X).``, the atoms saying
    that they are surely defined are added to the body.
    """
    library = context.lib.library
    location = guarantee.location
    parameters = parameter_terms(context, location, context.program_parameters)

    def atom(
        function: SymbolSignature, arguments: Sequence[ast.terms.TermOrProjection]
    ) -> ast.terms.TermFunction:
        entry = ast.terms.ArgumentTuple(library, [*arguments, *parameters])
        return ast.terms.TermFunction(library, location, names[function], [entry])

    head = atom(guarantee.function, guarantee.arguments)
    values = (
        atom(term_signature(value), value.pool[0].arguments)
        for value in guarantee.values
    )
    return ast.statements.StatementRule(
        library,
        location,
        ast.head.HeadSimpleLiteral(library, create_literal(library, head)),
        [*(create_body_literal(library, value) for value in values), *guarantee.body],
    )


def _definedness_constraint(
    context: RewriteContext,
    function: SymbolSignature,
    name: str,
    is_defined: bool,
) -> ast.statements.StatementRule:
    """
    Generate ``:- f(X) = _, not MDF_f(X).`` or ``:- SDF_f(X), not f(X) = _.``

    The former is the one for terms that are defined. Given that ``name`` is the
    respective auxiliary predicate, the constraints hold in all answer sets. Clasp uses
    them to derive that the body of a rule holds from ``f(X)`` being defined, and that
    ``f(X)`` is defined from the body.
    """
    library = context.lib.library
    location = _location(library)
    arguments = [
        ast.terms.TermVariable(library, location, f"X{i}")
        for i in range(function.arity)
    ]
    parameters = parameter_terms(context, location, context.program_parameters)
    entry = ast.terms.ArgumentTuple(library, [*arguments, *parameters])
    atom = ast.terms.TermFunction(library, location, name, [entry])
    term = ast.terms.TermFunction(
        library,
        location,
        function.name,
        [ast.terms.ArgumentTuple(library, arguments)],
    )
    anonymous = ast.terms.TermVariable(library, location, "_", anonymous=True)
    test = make_equation(library, location, term, anonymous)
    literal = create_literal(library, atom)
    negated = ast.literals.Sign.Single
    if is_defined:
        literal = literal.update(library, sign=negated)
    else:
        test = test.update(library, sign=negated)
    pair = [test, literal] if is_defined else [literal, test]
    false = ast.literals.LiteralBoolean(
        library, location, ast.literals.Sign.NoSign, False
    )
    return ast.statements.StatementRule(
        library,
        location,
        ast.head.HeadSimpleLiteral(library, false),
        [ast.body.BodySimpleLiteral(library, item) for item in pair],
    )


@dataclass
class _Part:
    """A program part and the auxiliary predicates of the functions it assigns."""

    name: str
    parameters: Sequence[str] = ()
    functions: dict[SymbolSignature, str] = field(default_factory=dict)
    #: Functions for which the auxiliary atoms are missing or incomplete.
    projected: set[SymbolSignature] = field(default_factory=set)
    #: The function terms that the rules of the part surely assign.
    guarantees: list[Guarantee] = field(default_factory=list)
    #: The functions assigned by choices.
    chosen: set[SymbolSignature] = field(default_factory=set)
    #: The functions for which the guarantees are useful.
    guaranteed: set[SymbolSignature] = field(default_factory=set)
    #: The statements saying that these terms are defined, with the names of the
    #: parameters that they use.
    guarantee_statements: list[tuple[Sequence[str], Statement]] = field(
        default_factory=list
    )


class ProgramParts:
    """
    Record which program part assigns which intensional functions.

    As in clingo, parts are identified by their name and number of parameters, and
    statements before the first ``#program`` directive belong to ``base``.
    """

    def __init__(self, context: RewriteContext) -> None:
        """Start in the ``base`` part."""
        self._context = context
        self._base = self._current = _Part("base")
        self._parts = {("base", 0): self._base}
        self._assigning: dict[SymbolSignature, list[_Part]] = {}
        #: The parameter names of the directive that is currently in effect.
        self._active: tuple[str, ...] = ()
        #: The parts whose parameter names have been taken from a directive.
        self._named: set[tuple[str, int]] = set()

    def forget_parameters(self) -> None:
        """Take the names of the parameters from the next directives."""
        self._named.clear()

    def restart(self) -> None:
        """Return to the beginning of the program for a second pass."""
        self._current = self._base
        self._active = ()

    def enter(self, directive: ast.statements.StatementProgram) -> None:
        """Continue with the part that a ``#program`` directive selects."""
        name, parameters = directive.name, directive.arguments
        key = (name, len(parameters))
        self._current = self._parts.setdefault(key, _Part(name, parameters))
        if key not in self._named:
            self._named.add(key)
            self._current.parameters = parameters
        self._active = tuple(parameters)

    def assign(self, functions: Iterable[SymbolSignature]) -> None:
        """Record that the current part assigns the functions."""
        for function in functions:
            parts = self._assigning.setdefault(function, [])
            if self._current not in parts:
                parts.append(self._current)

    def maybe_defined_name(self, function: SymbolSignature) -> str:
        """
        Return the auxiliary predicate for a function assigned in the current part.

        Each part has its own predicate, so that grounding one part does not redefine
        the auxiliary atoms of another.
        """
        return self._maybe_defined_name(self._current, function)

    def _maybe_defined_name(self, part: _Part, function: SymbolSignature) -> str:
        """Return the auxiliary predicate for a function assigned in the given part."""
        name = part.functions.get(function)
        if name is None:
            arity = function.arity + len(part.parameters)
            name = self._context.lib.fresh_part_name(
                maybe_defined_name(function.name, self._context.prefix_function),
                arity,
                part.name,
            )
            part.functions[function] = name
            self._context.auxiliary_predicates.append(SymbolSignature(name, arity))
        return name

    def derive_from(
        self, functions: Iterable[SymbolSignature], others: Sequence[SymbolSignature]
    ) -> list[str] | None:
        """
        Return the auxiliary predicates from which those of functions can be derived.

        A rule of the current part assigns values that depend on the ``others`` to the
        ``functions``. The result is ``None``, and no dependency is recorded, if the auxiliary atoms of some of them do not cover all their
        terms, because they are assigned in several parts, for each value of a parameter,
        or outside of the program. Recursive functions are excluded as well: since the
        auxiliary atoms ignore the values, there could be infinitely many.
        """
        functions = set(functions)
        # None of the others may depend on the functions.
        excluded = functions | {
            dependent.function for dependent in self._dependents(functions)
        }
        names: list[str] = []
        for other in others:
            parts = self._assigning.get(other, [])
            if (
                len(parts) != 1
                or parts[0].parameters
                or other in self._context.declared_functions
                or other in excluded
            ):
                return None
            names.append(self._maybe_defined_name(parts[0], other))
        part = self._current
        dependents = {
            Dependent(function, part.name, tuple(part.parameters))
            for function in functions
        }
        for other in others:
            self._context.dependents.setdefault(other, set()).update(dependents)
        return names

    def _dependents(self, functions: Iterable[SymbolSignature]) -> set[Dependent]:
        """Return the direct and indirect dependents of the functions."""
        result: set[Dependent] = set()
        pending = list(functions)
        while pending:
            new = self._context.dependents.get(pending.pop(), set()) - result
            result |= new
            pending.extend(dependent.function for dependent in new)
        return result

    def add_guarantee(self, guarantee: Guarantee) -> None:
        """Record that a rule of the current part surely assigns a function."""
        self._current.guarantees.append(replace(guarantee, parameters=self._active))

    def add_chosen(self, function: SymbolSignature) -> None:
        """Record that a choice in the current part assigns a function."""
        self._current.chosen.add(function)

    def select_guarantees(self) -> None:
        """
        Keep the guarantees that hold and help clasp.

        If a value consists of other functions, all of them need a guarantee in the same
        part. Since clasp propagates plain rules itself, a guarantee only helps if it
        relies on a choice, directly or indirectly.
        """
        for part in self._parts.values():
            guaranteed: set[SymbolSignature] = set()
            useful: set[SymbolSignature] = set()
            # Large instances have many assignments, but only a few different ones here.
            different = {
                (
                    guarantee.function,
                    frozenset(map(term_signature, guarantee.values)),
                    guarantee.is_choice,
                )
                for guarantee in part.guarantees
            }
            size = -1
            while size < len(guaranteed) + len(useful):
                size = len(guaranteed) + len(useful)
                for function, values, is_choice in different:
                    if values <= guaranteed:
                        guaranteed.add(function)
                        if is_choice or values & useful:
                            useful.add(function)
            part.guarantees = [
                guarantee
                for guarantee in part.guarantees
                if guaranteed.issuperset(map(term_signature, guarantee.values))
            ]
            part.guaranteed = useful

    def _bounded(self, part: _Part) -> set[SymbolSignature]:
        """
        Return the functions that are only defined where ``MDF_f`` of the part holds.

        This requires that all rules for the function are known and belong to a part that
        is only grounded once. Only functions whose values depend on a choice are
        returned, since clasp does not have to guess the others.
        """
        if not self._context.is_complete or part.parameters:
            return set()
        chosen = part.chosen | {
            dependent.function for dependent in self._dependents(part.chosen)
        }
        return {
            function
            for function in chosen - self._context.declared_functions
            if self._assigning[function] == [part]
        }

    def enter_final(self) -> None:
        """Select the functions with projected tests in the current part."""
        self._select_projected(self._current)

    def _select_projected(self, part: _Part) -> None:
        """Select the functions with projected tests in the given part."""
        self._context.projected_functions = self._bounded(part) | {
            function
            for function in part.guaranteed - self._context.declared_functions
            if self._assigning[function] == [part]
        }

    def add_guarantees(self, rewrite: Callable[[Statement], None]) -> None:
        """
        Generate statements saying that functions are defined where surely assigned.

        They are only generated for functions that the program tests for being defined.
        ``rewrite`` applies the remaining steps of the pipeline to a statement.
        """
        context = self._context
        tested = frozenset(context.tested_functions)
        for part in self._parts.values():
            context.set_program_parameters(part.parameters)
            self._select_projected(part)
            constrained = part.guaranteed & tested
            needed = set(constrained)
            size = 0
            while size < len(needed):
                size = len(needed)
                for guarantee in part.guarantees:
                    if guarantee.function in needed:
                        needed.update(map(term_signature, guarantee.values))
            names: dict[SymbolSignature, str] = {}
            for function in sorted(needed):
                arity = function.arity + len(part.parameters)
                name = context.lib.fresh_part_name(
                    surely_defined_name(function.name, context.prefix_function),
                    arity,
                    part.name,
                )
                names[function] = name
                context.auxiliary_predicates.append(SymbolSignature(name, arity))
            rules: list[tuple[Sequence[str], ast.statements.StatementRule]] = []
            for guarantee in part.guarantees:
                if guarantee.function in needed:
                    context.set_program_parameters(guarantee.parameters)
                    rules.append(
                        (
                            guarantee.parameters,
                            _guarantee_rule(context, guarantee, names),
                        )
                    )
            context.set_program_parameters(part.parameters)
            rules.extend(
                (
                    part.parameters,
                    _definedness_constraint(context, function, names[function], False),
                )
                for function in sorted(constrained)
            )
            rules.extend(
                (
                    part.parameters,
                    _definedness_constraint(
                        context, function, part.functions[function], True
                    ),
                )
                for function in sorted(self._bounded(part) & tested)
            )
            for parameters, rule in rules:
                context.set_program_parameters(parameters)
                statement = Statement(context.lib.library, rule)
                rewrite(statement)
                part.guarantee_statements.append((parameters, statement))
        context.set_program_parameters(())

    def _add_projected(self) -> None:
        """Record the functions whose constraints cannot rely on auxiliary atoms."""
        # Functions declared in the context but not assigned belong to ``base``.
        self._base.projected |= (
            self._context.constrained_functions - self._assigning.keys()
        )
        # If a function of an earlier program is assigned again, the auxiliary atoms
        # that this program derives from those of the function are incomplete.
        reassigned = self._context.declared_functions & self._assigning.keys()
        for function, name, parameters in self._dependents(reassigned):
            part = self._parts.setdefault(
                (name, len(parameters)), _Part(name, parameters)
            )
            part.projected.add(function)

    def constraints(
        self, shown: Collection[SymbolSignature] = ()
    ) -> list[ast.statements.Statement]:
        """
        Generate the uniqueness constraints to append to the program.

        The assignments of the functions in ``shown`` are shown in the parts that
        assign them.

        A ``#program`` directive precedes the constraints of each part other than
        the one in which the program ends.
        """
        context = self._context
        library = context.lib.library
        location = _location(library)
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
        self._add_projected()
        current = (self._current.name, self._active)

        def enter(part: _Part, parameters: Sequence[str]) -> None:
            """Continue in the part, with the given names of its parameters."""
            nonlocal current
            if current != (part.name, tuple(parameters)):
                current = (part.name, tuple(parameters))
                result.append(
                    ast.statements.StatementProgram(
                        library, location, part.name, parameters
                    )
                )

        for part in self._parts.values():
            if not part.functions and not part.projected:
                continue
            enter(part, part.parameters)
            result.extend(
                _functional_constraint(context, function, name, part.parameters)
                for function, name in sorted(part.functions.items())
            )
            result.extend(
                _functional_constraint(context, function)
                for function in sorted(part.projected)
            )
            for parameters, statement in part.guarantee_statements:
                enter(part, parameters)
                result.extend(statement.rewritten)
            enter(part, part.parameters)
            result.extend(
                show_assignment(context, location, function)
                for function in sorted(
                    (part.functions.keys() | part.projected).intersection(shown)
                )
            )
        return result
