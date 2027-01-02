"""
Expansion of pools.

In clingo, ``p(f;2).`` abbreviates ``p(f). p(2).`` Clingo expands pools at the end of the
rewriting. This is too late for programs with functions: unnesting would add the
equation ``f = FUN`` to both rules, so that ``p(2)`` would depend on ``f``. Hence, all
pools are expanded before any other step, which then never sees a pool.

As in clingo, a pool in an aggregate element or conditional literal is expanded
into several elements or literals, and any other pool into several statements.

Negated literals are an exception. In clingo, ``q :- not p(1;2).`` stands for
``q :- not p(1). q :- not p(2).``, so that the number of rules is exponential in the
number of such literals. Here, their pools are kept in bodies and conditions, and
:mod:`~funasp.ast._rewritings.negated_conditions` replaces each literal by one auxiliary
atom. The same holds for pools in the bounds of negated aggregates.

Set aggregates and choices are another exception. Clingo counts a comparison like
``X != (3;4) : q(X)`` only once for each ``X``, but it would count several elements
separately. Hence, the pools in such elements are kept as well, and
:mod:`~funasp.ast._rewritings.negated_conditions` calls :meth:`PoolExpander.alternatives`.
"""

from itertools import chain, product
from typing import Any, Iterable

from clingo_funasp import ast
from clingo_funasp.core import Library

from funasp.ast._rewritings.context import RewriteContext

_Pooled = ast.terms.TermFunction | ast.terms.TermTuple | ast.terms.TermAbsolute

_Aggregate = (
    ast.body.BodyAggregate
    | ast.body.BodySetAggregate
    | ast.head.HeadAggregate
    | ast.head.HeadSetAggregate
)

#: The terms in the elements and the guard of a theory atom have no pools, but its
#: arguments and the conditions of its elements do.
_TheoryAtom = ast.body.BodyTheoryAtom | ast.head.HeadTheoryAtom

#: The attributes of a directive in which a pool stands for several directives.
_DIRECTIVES: dict[Any, tuple[str, ...]] = {
    ast.statements.StatementExternal: ("atom", "external_type"),
    ast.statements.StatementHeuristic: ("atom", "weight", "priority", "modifier"),
    ast.statements.StatementProject: ("atom",),
    ast.statements.StatementShow: ("term",),
}

_Simple = ast.body.BodySimpleLiteral | ast.head.HeadSimpleLiteral


def is_counted_by_variables(
    element: Any,
) -> bool:
    """
    Return whether clingo counts an element by the variables of its main literal.

    These are the comparisons and Boolean constants in set aggregates and choices.
    """
    return isinstance(element, ast.aggregates.SetAggregateElement) and not isinstance(
        element.literal, ast.literals.LiteralSymbolic
    )


class PoolExpander:
    """Expand the pools in a statement."""

    def __init__(self, library: Library) -> None:
        """Initialize the expander."""
        self.library = library

    def expand(self, node: Any) -> list[Any]:
        """
        Return a copy of the node for each combination of pool entries.

        The path has the index of the entry chosen for each pool, in the order in
        which a traversal finds the pools. A chosen entry may contain further pools.
        """
        result: list[Any] = []
        path: list[int] = []
        while True:
            sizes: list[int] = []

            def choose(child: Any) -> Any:
                chosen = child
                if isinstance(child, _Pooled) and len(child.pool) > 1:
                    if len(sizes) == len(path):
                        path.append(0)
                    entry: Any = child.pool[path[len(sizes)]]
                    sizes.append(len(child.pool))
                    chosen = child.update(self.library, pool=[entry])
                new = chosen.transform(self.library, choose)
                if new is None and chosen is not child:
                    return chosen
                return new

            result.append(choose(node) or node)
            while path and path[-1] + 1 == sizes[len(path) - 1]:
                path.pop()
            if not path:
                return result
            path[-1] += 1

    def expand_guards(self, node: Any) -> list[Any]:
        """Return a copy of an aggregate for each combination of values of its bounds."""
        guards: Iterable[Any] = (node.left, node.right)
        lefts, rights = (self.expand(g) if g is not None else [g] for g in guards)
        return [
            node.update(self.library, left=left, right=right)
            for left, right in product(lefts, rights)
        ]

    def expand_arguments(self, node: Any) -> list[Any]:
        """Return a copy of a theory atom for each combination of its arguments."""
        return [node.update(self.library, name=name) for name in self.expand(node.name)]

    def expand_element(self, element: Any) -> list[Any]:
        """Expand an element or conditional literal unless its copies would be counted."""
        if is_counted_by_variables(element):
            return [element]
        return self.alternatives(element)

    def alternatives(self, element: Any) -> list[Any]:
        """Expand an element or conditional literal, except for negated conditions."""
        conditions = [
            (
                [literal]
                if literal.sign == ast.literals.Sign.Single
                else self.expand(literal)
            )
            for literal in element.condition
        ]
        return [
            new.update(self.library, condition=list(condition))
            for new in self.expand(element.update(self.library, condition=[]))
            for condition in product(*conditions)
        ]

    def expand_elements(self, node: Any) -> Any:
        """Expand the elements of an aggregate or optimization statement."""
        # Clingcon adds up the elements of a theory atom even if they are equal.
        expand = self.expand if isinstance(node, _TheoryAtom) else self.expand_element
        elements = [new for element in node.elements for new in expand(element)]
        return node.update(self.library, elements=elements)

    def expand_disjunction(self, node: ast.head.HeadDisjunction) -> list[Any]:
        """Return a copy of the disjunction for each combination of its literals."""
        alternatives: list[list[list[Any]]] = [
            (
                [self.expand_element(element)]
                if isinstance(element, ast.head.HeadConditionalLiteral)
                else [[literal] for literal in self.expand(element)]
            )
            for element in node.elements
        ]
        return [
            node.update(self.library, elements=list(chain(*combination)))
            for combination in product(*alternatives)
        ]

    def expand_part(self, node: Any) -> list[Any]:
        """Return the replacements of a head or body literal, one for each statement."""
        if isinstance(node, _Simple):
            is_kept = (
                isinstance(node, ast.body.BodySimpleLiteral)
                and node.literal.sign == ast.literals.Sign.Single
            )
            return [node] if is_kept else self.expand(node)
        if isinstance(node, _TheoryAtom):
            node = self.expand_elements(node)
            if getattr(node, "sign", None) == ast.literals.Sign.Single:
                return [node]
            return self.expand_arguments(node)
        if isinstance(node, ast.head.HeadDisjunction):
            return self.expand_disjunction(node)
        assert isinstance(node, _Aggregate)
        node = self.expand_elements(node)
        if getattr(node, "sign", None) == ast.literals.Sign.Single:
            return [node]
        return self.expand_guards(node)


def has_alternatives(library: Library, element: Any) -> bool:
    """Return whether clingo counts an element only once in spite of its pools."""
    return (
        is_counted_by_variables(element)
        and len(PoolExpander(library).alternatives(element)) > 1
    )


def expand_pools(
    context: RewriteContext, statement: ast.statements.Statement
) -> list[ast.statements.Statement]:
    """
    Expand the pools of a statement.

    For example, ``p(f;2) :- q.`` becomes ``p(f) :- q.`` and ``p(2) :- q.``
    """
    expander = PoolExpander(context.lib.library)
    if isinstance(statement, ast.statements.StatementOptimize):
        return [expander.expand_elements(statement)]
    heads: list[dict[str, Any]]
    if isinstance(statement, ast.statements.StatementRule):
        heads = [{"head": head} for head in expander.expand_part(statement.head)]
    elif isinstance(statement, ast.statements.StatementWeakConstraint):
        heads = [{"tuple": tuple_} for tuple_ in expander.expand(statement.tuple)]
    elif isinstance(statement, ast.statements.StatementEdge):
        edges = [new for edge in statement.pool for new in expander.expand(edge)]
        heads = [{"pool": [edge]} for edge in edges]
    elif isinstance(statement, tuple(_DIRECTIVES)):
        names = [
            name
            for name in _DIRECTIVES[type(statement)]
            if getattr(statement, name) is not None
        ]
        heads = [
            dict(zip(names, terms))
            for terms in product(
                *(expander.expand(getattr(statement, name)) for name in names)
            )
        ]
    else:
        return [statement]
    # The checks above ensure that the statement has a body.
    node: Any = statement
    body: list[list[list[Any]]] = []
    for literal in node.body:
        if isinstance(literal, ast.body.BodyConditionalLiteral):
            body.append([expander.expand_element(literal)])
        else:
            body.append([[new] for new in expander.expand_part(literal)])
    return [
        node.update(context.lib.library, **head, body=list(chain(*combination)))
        for head, *combination in product(heads, *body)
    ]
