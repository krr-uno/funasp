"""
Statements telling clasp which function terms are defined.

Programs may test whether a function is defined, as in ``p(X) :- f(X) = _.`` Clasp is told
which terms are surely defined, i.e., assigned by a choice of at least one value, or by a
rule whose value consists of such terms::

    SDF_f(X) :- #count{ V : p(X,V) } >= 1, q(X).
    :- SDF_f(X), not Ff(X,_).

The constraint holds in all answer sets. It makes clasp derive that ``f(X)`` is defined
instead of guessing it. Conversely, if ``f(X)`` has to be defined, clasp derives that one of
the rules for it applies from the constraint::

    :- Ff(X,_), not MDF_f(X).

It is only added if the program is complete, since rules added later may define ``f(X)``.

The rules that surely assign a function are found in ``assigned_terms.py``. This module
selects the ones that hold and help clasp, and then generates the statements.
"""

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

from clingo_funasp import ast

from funasp.ast._rewritings.context import RewriteContext
from funasp.ast._rewritings.program_parts import Part, ProgramParts
from funasp.ast._rewritings.types import SymbolSignature
from funasp.core import surely_defined_name
from funasp.util.ast import (
    create_body_literal,
    create_literal,
    generated_location,
    make_equation,
    parameter_terms,
)


@dataclass
class Guarantee:
    """
    A function term that is defined whenever the body of a rule holds.

    If the assigned value contains other functions, their terms are the ``values``,
    which have to be defined as well. If ``is_choice`` is true, the rule is a choice of
    at least one value. The ``parameters`` are the names of the program parameters
    in the rule.
    """

    function: SymbolSignature
    arguments: Sequence[ast.terms.Term]
    body: Sequence[ast.body.BodyLiteral]
    location: Any
    values: Sequence[ast.terms.TermFunction] = ()
    is_choice: bool = False
    parameters: Sequence[str] = ()

    @property
    def value_functions(self) -> frozenset[SymbolSignature]:
        """The functions that the assigned value consists of."""
        return frozenset(map(term_signature, self.values))


@dataclass
class AssignmentRecord:
    """What the rules of a program part say about the functions that they assign."""

    #: The function terms that the rules surely assign.
    guarantees: list[Guarantee] = field(default_factory=list)
    #: The functions assigned by choices.
    chosen: set[SymbolSignature] = field(default_factory=set)


@dataclass
class Definedness:
    """What clasp can be told about the functions that a program part assigns."""

    #: The function terms that are surely defined.
    guarantees: Sequence[Guarantee]
    #: The functions for which these guarantees are useful.
    guaranteed: frozenset[SymbolSignature]
    #: The functions that are only defined where the auxiliary atom ``MDF_f`` holds.
    bounded: frozenset[SymbolSignature]
    #: The functions for which clasp benefits from sharing one atom for all tests.
    projected: frozenset[SymbolSignature]


def term_signature(term: ast.terms.TermFunction) -> SymbolSignature:
    """Return the signature of a function term without pools."""
    return SymbolSignature(term.name, len(term.pool[0].arguments))


def _select_guarantees(
    guarantees: Sequence[Guarantee],
) -> tuple[list[Guarantee], frozenset[SymbolSignature]]:
    """
    Return the guarantees that hold and the functions for which they help clasp.

    If a value consists of other functions, all of them need a guarantee in the same
    part. Since clasp propagates plain rules itself, a guarantee only helps if it
    relies on a choice, directly or indirectly.
    """
    guaranteed: set[SymbolSignature] = set()
    useful: set[SymbolSignature] = set()
    # Large instances have many assignments, but only a few different ones here.
    different = {
        (guarantee.function, guarantee.value_functions, guarantee.is_choice)
        for guarantee in guarantees
    }
    size = -1
    while size < len(guaranteed) + len(useful):
        size = len(guaranteed) + len(useful)
        for function, values, is_choice in different:
            if values <= guaranteed:
                guaranteed.add(function)
                if is_choice or values & useful:
                    useful.add(function)
    holding = [
        guarantee for guarantee in guarantees if guarantee.value_functions <= guaranteed
    ]
    return holding, frozenset(useful)


def analyze_definedness(
    context: RewriteContext, program: ProgramParts, part: Part, record: AssignmentRecord
) -> Definedness:
    """Determine what is known about the functions that a program part assigns."""
    guarantees, guaranteed = _select_guarantees(record.guarantees)

    def own(functions: Iterable[SymbolSignature]) -> frozenset[SymbolSignature]:
        """Return the functions for which all rules are known and belong to the part."""
        return frozenset(
            function
            for function in functions
            if function not in context.declared_functions
            and program.only_part(function) is part
        )

    bounded = frozenset[SymbolSignature]()
    # The part must only be grounded once. Clasp does not have to guess the functions
    # whose values do not depend on a choice.
    if context.is_complete and not part.parameters:
        bounded = own(
            record.chosen.union(
                dependent.function
                for dependent in context.all_dependents(record.chosen)
            )
        )
    return Definedness(guarantees, guaranteed, bounded, bounded | own(guaranteed))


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
    parameters = parameter_terms(library, location, context.program_parameters)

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
    location = generated_location(library)
    arguments = [
        ast.terms.TermVariable(library, location, f"X{i}")
        for i in range(function.arity)
    ]
    parameters = parameter_terms(library, location, context.program_parameters)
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


def definedness_rules(
    context: RewriteContext,
    part: Part,
    definedness: Definedness,
    tested: Iterable[SymbolSignature],
) -> Iterable[ast.statements.StatementRule]:
    """
    Generate the rules and constraints saying where the tested functions are defined.

    The rules are yielded after setting the program parameters that they use.
    """
    constrained = definedness.guaranteed.intersection(tested)
    needed = set(constrained)
    size = 0
    while size < len(needed):
        size = len(needed)
        for guarantee in definedness.guarantees:
            if guarantee.function in needed:
                needed |= guarantee.value_functions
    names = {
        function: context.add_part_predicate(
            surely_defined_name(function.name, context.prefix_function),
            function.arity,
            part.name,
            part.parameters,
        )
        for function in sorted(needed)
    }
    for guarantee in definedness.guarantees:
        if guarantee.function in needed:
            context.set_program_parameters(guarantee.parameters)
            yield _guarantee_rule(context, guarantee, names)
    context.set_program_parameters(part.parameters)
    for function in sorted(constrained):
        yield _definedness_constraint(context, function, names[function], False)
    for function in sorted(definedness.bounded.intersection(tested)):
        yield _definedness_constraint(
            context, function, part.predicates[function], True
        )
