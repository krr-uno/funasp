"""
Rewriting of ``#some`` assignments.

The parser desugars ``f(t) := #some{ v1: c1; ... } :- B.`` into the head
aggregate ``FSf(t) = #sum { v1: NONE: c1; ... } :- B.`` where the ``FS``
prefix marks the ``#some``. This module rewrites it into a choice with the
"someness" semantics::

    { Ff(t,v1): c1; ... } = 1 :- #count{ v1: c1; ... } >= 1, B.

i.e. exactly one value is chosen whenever at least one candidate exists.
The ``FS`` marker is unambiguous: user-written function names cannot start
with an uppercase letter, so ``F`` + name never yields ``FS...``.

An empty ``#some{ }`` is treated like ``#some{ 0 : #false }``, so that the function is still
known to be intensional and undefined.

Each function on the left gets its own choice. Pools like ``f(a;b)`` were expanded
before. This step runs before the prefix renaming pass, so the marker is always the
parser's literal ``FS``.

Once the intensional functions are known, ``bind_some_arguments`` moves the arguments
that may have several values or none to the body, so that ``f(X+1) := #some{ ... }``
becomes::

    { Ff(ARG,v1): c1; ... } = 1 :- ARG = X+1, #count{ v1: c1; ... } >= 1, B.

With ``X+1`` in the choice, an undefined argument would remove the elements of the choice,
but not the rule, which requires one of them. Then, there would be no answer set. The
same applies to intensional functions like in ``f(g(X)) := #some{ ... }``. A choice over
``Ff(1..2,v)`` would range over both functions and select a value for only one of them.

Variables that only occur in the function and in aggregates, like ``X`` in
``f(X) := #some{ Y : p(X,Y) }.``, are unsafe. In the choice, they would be local to its
elements, so that it would select one value for all functions together. The equation
``X = X`` in the body makes them global, so that clingo reports them.
"""

from typing import Any, Sequence

from clingo_funasp import ast, symbol

from funasp.ast import PARSER_PREFIX, SOME_MARKER
from funasp.ast._rewritings.collectors import collect_variables
from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.literals import UnnestFunctionsInLiteralsTransformer
from funasp.ast._rewritings.negated_conditions import global_variables
from funasp.util.ast import FreshVariableGenerator, is_total, make_equation

#: The prefix the parser generates for ``#some`` assignments.
SOME_PREFIX = PARSER_PREFIX + SOME_MARKER


def _some_term(statement: ast.statements.Statement) -> ast.terms.TermFunction | None:
    """Return the marked term on the left of a ``#some`` assignment."""
    if (
        isinstance(statement, ast.statements.StatementRule)
        and isinstance(head := statement.head, ast.head.HeadAggregate)
        and head.left is not None
        and isinstance(term := head.left.term, ast.terms.TermFunction)
        and term.name.startswith(SOME_PREFIX)
    ):
        return term
    return None


def is_some_assignment(statement: ast.statements.Statement) -> bool:
    """Return whether a statement is a ``#some`` assignment as given by the parser."""
    return _some_term(statement) is not None


def rewrite_some_assignments(
    context: RewriteContext, statement: ast.statements.Statement
) -> ast.statements.Statement:
    """Rewrite a ``#some`` assignment into a choice, leaving others unchanged."""

    term = _some_term(statement)
    if term is None:
        return statement
    assert isinstance(statement, ast.statements.StatementRule)
    head = statement.head
    assert isinstance(head, ast.head.HeadAggregate)
    assert head.left is not None
    assert head.left.relation == ast.literals.Relation.Equal
    assert head.right is None

    name = PARSER_PREFIX + term.name[len(SOME_PREFIX) :]
    (entry,) = term.pool
    return _rewrite_some(context, statement, head, name, entry.arguments)


def _no_value(context: RewriteContext, location: Any) -> ast.head.HeadAggregateElement:
    """Return the element ``0 : #false``, which has no instances."""
    library = context.lib.library
    zero = ast.terms.TermSymbolic(library, location, symbol.Number(library, 0))
    false = ast.literals.LiteralBoolean(
        library, location, ast.literals.Sign.NoSign, False
    )
    return ast.head.HeadAggregateElement(library, location, [zero], false, [false])


def _rewrite_some(
    context: RewriteContext,
    statement: ast.statements.StatementRule,
    head: ast.head.HeadAggregate,
    name: str,
    arguments: Sequence[ast.terms.Term | ast.terms.Projection],
) -> ast.statements.Statement:
    """Build the choice statement for a ``#some`` head."""

    library = context.lib.library

    choice_elements: list[ast.aggregates.SetAggregateElement] = []
    count_elements: list[ast.body.BodyAggregateElement] = []
    # Without elements, one that never applies keeps the function in the statement.
    for element in head.elements or [_no_value(context, head.location)]:
        if len(element.tuple) == 1:
            value: ast.terms.Term = element.tuple[0]
        else:
            value = ast.terms.TermTuple(
                library,
                head.location,
                [ast.terms.ArgumentTuple(library, list(element.tuple))],
            )
        atom = ast.terms.TermFunction(
            library,
            head.location,
            name,
            [ast.terms.ArgumentTuple(library, [*arguments, value])],
        )
        literal = ast.literals.LiteralSymbolic(
            library, head.location, ast.literals.Sign.NoSign, atom
        )
        choice_elements.append(
            ast.aggregates.SetAggregateElement(
                library, element.location, literal, list(element.condition)
            )
        )
        count_elements.append(
            ast.body.BodyAggregateElement(
                library, element.location, list(element.tuple), list(element.condition)
            )
        )

    new_head = ast.head.HeadSetAggregate(
        library,
        head.location,
        None,
        choice_elements,
        ast.literals.RightGuard(
            library,
            ast.literals.Relation.Equal,
            ast.terms.TermSymbolic(library, head.location, symbol.Number(library, 1)),
        ),
    )
    count_aggregate = ast.body.BodyAggregate(
        library,
        head.location,
        ast.literals.Sign.NoSign,
        None,
        ast.aggregates.AggregateFunction.Count,
        count_elements,
        ast.literals.RightGuard(
            library,
            ast.literals.Relation.GreaterEqual,
            ast.terms.TermSymbolic(library, head.location, symbol.Number(library, 1)),
        ),
    )
    new_body: list[ast.body.BodyLiteral] = [
        count_aggregate,
        *statement.body,
    ]
    return statement.update(library, head=new_head, body=new_body)


def bind_some_arguments(
    context: RewriteContext, statement: ast.statements.Statement
) -> ast.statements.Statement:
    """
    Move the arguments of a rewritten ``#some`` assignment to the body where needed.

    These are the arguments that do not have exactly one value. The statement must be
    a result of ``rewrite_some_assignments``, whose choice elements all assign the same
    function term.
    """
    library = context.lib.library
    assert isinstance(statement, ast.statements.StatementRule)
    head = statement.head
    assert isinstance(head, ast.head.HeadSetAggregate)

    unnester = UnnestFunctionsInLiteralsTransformer(
        library, context.intensional_functions, FreshVariableGenerator()
    )
    variable_generator = FreshVariableGenerator(collect_variables(statement))
    equations: list[ast.body.BodyLiteral] = []

    def bind(
        argument: ast.terms.Term | ast.terms.Projection,
    ) -> ast.terms.Term | ast.terms.Projection:
        """Replace an argument by a variable if it may not have exactly one value."""
        if isinstance(argument, ast.terms.Projection) or (
            is_total(argument) and unnester.unnest(argument, outer=False) is None
        ):
            return argument
        variable = variable_generator.fresh_variable(library, head.location, "ARG")
        equation = make_equation(library, argument.location, variable, argument)
        equations.append(ast.body.BodySimpleLiteral(library, equation))
        return variable

    bound: list[ast.terms.Term | ast.terms.Projection] | None = None
    elements: list[ast.aggregates.SetAggregateElement] = []
    for element in head.elements:
        literal = element.literal
        assert isinstance(literal, ast.literals.LiteralSymbolic)
        atom = literal.atom
        assert isinstance(atom, ast.terms.TermFunction)
        *arguments, value = atom.pool[0].arguments
        if bound is None:
            bound = [bind(argument) for argument in arguments]
        entry = ast.terms.ArgumentTuple(library, [*bound, value])
        literal = literal.update(library, atom=atom.update(library, pool=[entry]))
        elements.append(element.update(library, literal=literal))
    # Variables of the function are global. If they only occurred in the choice and in
    # aggregates of the body, clingo would consider them local.
    extended = statement.update(library, body=[*equations, *statement.body])
    variables = set[str]().union(*map(collect_variables, bound or ()))
    for name in sorted(variables - global_variables(extended) - {"_"}):
        variable = ast.terms.TermVariable(library, head.location, name)
        equation = make_equation(library, head.location, variable, variable)
        equations.append(ast.body.BodySimpleLiteral(library, equation))
    if not equations:
        return statement
    return statement.update(
        library,
        head=head.update(library, elements=elements),
        body=[*equations, *statement.body],
    )
