"""
Random programs together with a reference translation into plain ASP.

Each program is built as a small tree, from which two texts are generated: the
program with functions, and an equivalent one for clingo. The latter follows the
translation in the paper (make the program plain, then flatten it) without using any
code of funasp. It is deliberately simple:

- every occurrence of a function ``f(t)`` becomes a variable ``V`` with ``value_f(t,V)``,
- every negated literal and every comparison in a set aggregate that contains a function
  gets an auxiliary rule,
- every pool is expanded into copies of the statement, element or literal,
- a negated literal or aggregate also holds if it has undefined arithmetic,
- a negated literal or aggregate with intervals holds unless they have values and the
  literal without its negation holds for all of them,
- the functions and intervals in another main literal of a conditional literal become
  variables, whose values are given in the condition,
- a comparison in a head is a constraint that is only imposed if its functions are defined,
  while a negated atom there is the same as its negation in the body, and
- functions are unique because of ``:- value_f(X,V), value_f(X,W), V < W.``

Variables range over the predicate ``d`` or are bound by an aggregate, so that all
programs are safe. The auxiliary rules use ``aux0`` for all values that they may have.

Arithmetic and intervals only occur in negated literals except for comparisons in heads, in main literals of conditional
literals and in the bounds of negated aggregates, because funasp and clingo treat undefined
operations differently on purpose. Atoms with functions in set aggregates are left out as well,
since the paper does not say how to count them.
"""

from dataclasses import dataclass, replace
from itertools import chain, count, product
from random import Random
from typing import Any, Iterable, Sequence

#: The arities of the functions that programs may assign.
FUNCTIONS = {"f": 1, "g": 0, "h": 2}

#: The predicates in heads and bodies. The one of ``-f(X)`` is not the function.
PREDICATES = ("p", "p", "q", "q", "-f")

OPERATORS = ("..", "+")


@dataclass(frozen=True)
class Term:
    """
    A variable or constant if there are no arguments, or a tuple without a name.

    The name ``..`` stands for an interval, whose arguments are the bounds, and ``+``
    for the sum of its arguments.
    """

    name: str
    pool: tuple[tuple["Term", ...], ...] = ()

    def __str__(self) -> str:
        if not self.pool:
            return self.name
        if self.name in OPERATORS:
            return f"({self.pool[0][0]}{self.name}{self.pool[0][1]})"
        return f"{self.name}({';'.join(','.join(map(str, a)) for a in self.pool)})"


@dataclass(frozen=True)
class Literal:
    """An atom, or a comparison if there is a relation."""

    sign: str
    left: Term
    relation: str = ""
    right: Term | None = None

    def __str__(self) -> str:
        if self.right is None:
            return f"{self.sign}{self.left}"
        return f"{self.sign}{self.left} {self.relation} {self.right}"


@dataclass(frozen=True)
class Conditional:
    """A conditional literal ``literal : d(Z), condition``."""

    literal: Literal
    condition: Literal

    def __str__(self) -> str:
        return f"{self.literal} : d(Z), {self.condition}"


@dataclass(frozen=True)
class Count:
    """
    An aggregate ``#count{ term : d(Z), condition } relation bound``.

    In a sum, the term is the weight and ``Z`` is added to the tuple.
    """

    sign: str
    term: Term
    condition: Literal
    relation: str
    bound: Term
    function: str = "#count"

    @property
    def suffix(self) -> str:
        """Return the rest of the tuple."""
        return ",Z" if self.function == "#sum" else ""

    def __str__(self) -> str:
        return (
            f"{self.sign}{self.function}"
            f"{{ {self.term}{self.suffix} : d(Z), {self.condition} }} "
            f"{self.relation} {self.bound}"
        )


@dataclass(frozen=True)
class SetCount:
    """A set aggregate ``{ literal : d(Z) } relation bound``."""

    literal: Literal
    relation: str
    bound: Term

    def __str__(self) -> str:
        return f"{{ {self.literal} : d(Z) }} {self.relation} {self.bound}"


@dataclass(frozen=True)
class Head:
    """
    A head that assigns a value to a function or derives an atom.

    The kind is ``atom``, ``assign``, ``some``, ``choice``, ``count``, ``constraint``,
    ``tests`` or ``tested`` for a choice or a head aggregate that ranges over a comparison,
    or ``literal`` for a comparison or negated atom. A choice with a ``limit`` has at least
    one element and at most as many as the value of this term.
    """

    kind: str
    target: Term | None = None
    value: Term | None = None
    condition: Literal | None = None
    bound: str = ""
    limit: Term | None = None

    def __str__(self) -> str:
        if self.limit is not None:
            return f"1 {replace(self, limit=None)} <= {self.limit}"
        return {
            "constraint": "",
            "literal": f"{self.condition}",
            "atom": f"{self.target}",
            "assign": f"{self.target} := {self.value}",
            "some": f"{self.target} := #some{{ Z : d(Z), {self.condition} }}",
            "count": f"{self.target} := #count{{ Z : d(Z), {self.condition} }}",
            "tests": f"{{ {self.condition} : d(Z) }}{self.bound}",
            "tested": f"#count{{ Z : {self.condition} : d(Z) }}{self.bound}",
            "choice": f"{{ {self.target} := Z : d(Z), {self.condition} }}{self.bound}",
        }[self.kind]


@dataclass(frozen=True)
class Variable:
    """
    A variable bound by ``d(X)`` or by an aggregate ``X+1 = #count{...}``.

    With weights, the aggregate is a sum. It may be recursive, so its value is bounded.
    """

    name: str
    offset: str = ""
    condition: Literal | None = None
    weights: tuple[Term, ...] = ()

    @property
    def bounds(self) -> str:
        """Return comparisons that ensure that a recursive sum has finitely many values."""
        return f"; -3 <= {self.name}; {self.name} <= 3" if self.weights else ""

    def __str__(self) -> str:
        if self.condition is None:
            return f"d({self.name})"
        name = f"{self.name}{self.offset}"
        if not self.weights:
            return f"{name} = #count{{ Z : d(Z), {self.condition} }}"
        elements = "; ".join(f"{w},Z : d(Z), {self.condition}" for w in self.weights)
        return f"{name} = #sum{{ {elements} }}{self.bounds}"


@dataclass(frozen=True)
class Rule:
    """A rule whose variables are all bound."""

    variables: tuple[Variable, ...]
    head: Head
    body: tuple[Any, ...]

    def __str__(self) -> str:
        body = "; ".join(map(str, [*self.variables, *self.body]))
        return f"{self.head} :- {body}."


class Generator:
    """Generate random programs."""

    def __init__(self, seed: int) -> None:
        """Initialize the generator, whose programs are determined by the seed."""
        self.random = Random(seed)
        self.has_arithmetic = False

    def term(self, variables: Sequence[str], depth: int) -> Term:
        """Generate a term."""
        if self.has_arithmetic and self.random.random() < 0.3:
            return self.arithmetic(variables)
        number = self.random.random()
        if depth == 0 or number < 0.35:
            return Term(self.random.choice([*variables, *variables, "1", "2", "a"]))
        if number < 0.45:
            return Term("g")
        if number < 0.5:
            return Term("u", (self.terms(variables, depth, 1),))
        if number < 0.55:
            return Term("", (self.terms(variables, depth, 2),))
        if number < 0.63:
            arities = self.random.choice([(1, 1), (1, 2), (2, 1)])
            name = self.random.choice("fu")
            return Term(name, tuple(self.terms(variables, depth, a) for a in arities))
        name = self.random.choice("fffh")
        return Term(name, (self.terms(variables, depth, FUNCTIONS[name]),))

    def arithmetic(self, variables: Sequence[str]) -> Term:
        """Generate an interval or a sum, which may be undefined."""
        bounds = [Term(name) for name in (*variables, *variables, "0", "1", "2", "g")]
        bounds.append(Term("f", ((Term(self.random.choice(variables)),),)))
        left, right = self.random.choice(bounds), self.random.choice(bounds)
        if self.random.random() < 0.3:
            return Term("+", ((left, Term("1")),))
        if self.random.random() < 0.2:
            left = Term("+", ((left, Term("1")),))
        return Term("..", ((left, right),))

    def terms(
        self, variables: Sequence[str], depth: int, number: int
    ) -> tuple[Term, ...]:
        """Generate the arguments of a term."""
        return tuple(self.term(variables, depth - 1) for _ in range(number))

    def sign(self) -> str:
        """Generate a negation, which is empty in half of the cases."""
        return self.random.choice(["", "", "not ", "not not "])

    def comparison(self, variables: Sequence[str]) -> Literal:
        """Generate a comparison."""
        relation = self.random.choice(["=", "=", "!=", "<"])
        left, right = self.term(variables, 2), self.term(variables, 1)
        return Literal(self.sign(), left, relation, right)

    def literal(self, variables: Sequence[str]) -> Literal:
        """Generate an atom, a comparison or a test whether a function is defined."""
        number = self.random.random()
        if number < 0.5:
            name = self.random.choice(PREDICATES)
            return Literal(self.sign(), Term(name, (self.terms(variables, 2, 1),)))
        if number < 0.6:
            function = Term("f", (self.terms(variables, 2, 1),))
            return Literal(self.sign(), function, "=", Term("_"))
        return self.comparison(variables)

    def local_literal(self, variables: Sequence[str]) -> Literal:
        """Generate a negated literal with the local variable ``W``."""
        local = Term("W")
        self.has_arithmetic = True
        value = self.term(variables, 1)
        self.has_arithmetic = False
        atom = Term("p", ((Term("", ((local, value),)),),))
        return self.random.choice(
            [
                Literal("not ", atom),
                Literal("not ", Term("f", ((local,),)), "=", value),
                Literal("not ", Term("h", ((local, value),)), "=", Term("_")),
            ]
        )

    def condition(self, variables: Sequence[str]) -> Literal:
        """Generate a literal of a body or condition, where negated ones may have arithmetic."""
        if self.random.random() < 0.8:
            return self.literal(variables)
        self.has_arithmetic = True
        literal = replace(self.literal(variables), sign="not ")
        self.has_arithmetic = False
        return literal

    def main_literal(self, variables: Sequence[str]) -> Literal:
        """Generate the main literal of a conditional literal, possibly with arithmetic."""
        if self.random.random() < 0.6:
            return self.literal(variables)
        self.has_arithmetic = True
        literal = self.literal(variables)
        self.has_arithmetic = False
        return replace(literal, sign=self.random.choice(["", "not not "]))

    def body_literal(self, variables: Sequence[str]) -> Any:
        """Generate a body literal."""
        local = [*variables, "Z"]
        number = self.random.random()
        if number < 0.1:
            return self.local_literal(variables)
        if number < 0.6:
            return self.condition(variables)
        if number < 0.75:
            return Conditional(self.main_literal(local), self.condition(local))
        relation = self.random.choice(["=", ">=", "<"])
        if number < 0.9:
            term = self.term(local, 1)
            sign = self.random.choice(["", "not ", "not not "])
            self.has_arithmetic = sign == "not "
            bound = self.term(variables, 1)
            self.has_arithmetic = False
            condition = self.condition(local)
            if self.random.random() < 0.3:
                weight = self.weight()
                return Count(sign, weight, condition, relation, bound, "#sum")
            return Count(sign, term, condition, relation, bound)
        comparison = expand(self.comparison(local))[0]
        return SetCount(comparison, relation, Term(self.random.choice("12")))

    def weight(self) -> Term:
        """Generate a weight of a sum, which often is the value of a function."""
        local = (Term("Z"),)
        functions = [Term("f", (local,)), Term("h", ((*local, Term("1")),))]
        weights = [*functions, functions[0], Term("g"), *local, Term("-1"), Term("-2")]
        return self.random.choice(weights)

    def head(self, variables: Sequence[str]) -> Head:
        """Generate a head."""
        kind = self.random.choices(
            [
                *("atom", "assign", "some", "choice", "count", "constraint"),
                *("tests", "tested", "literal"),
            ],
            [3, 3, 2, 2, 1, 1, 1, 1, 1],
        )[0]
        if kind == "literal":
            return Head(kind, condition=self.head_literal(variables))
        if kind in ("tests", "tested"):
            local = [*variables, "Z"]
            literal = self.comparison(local)
            if self.random.random() < 0.3:
                self.has_arithmetic = True
                literal = replace(self.comparison(local), sign="not ")
                self.has_arithmetic = False
            literal = expand(literal)[0]
            bound = self.random.choice(["", " = 1", " <= 1", " >= 2"])
            return Head(kind, None, None, literal, bound if kind == "tests" else " = 1")
        if kind == "constraint":
            return Head(kind)
        if kind == "atom":
            name = self.random.choice(PREDICATES)
            return Head(kind, Term(name, (self.terms(variables, 2, 1),)))
        name = self.random.choice("ffgh")
        arguments = tuple(
            Term(self.random.choice([*variables, *variables, "1"]))
            for _ in range(FUNCTIONS[name])
        )
        target = Term(name, (arguments,) if arguments else ())
        if kind == "assign":
            # A value like ``u(f(X))`` could lead to infinitely many terms.
            value = self.term(variables, 2)
            while is_constructed(value):
                value = self.term(variables, 2)
            return Head(kind, target, value)
        bound = self.random.choice(["", " = 1", " <= 1"]) if kind == "choice" else ""
        condition = self.condition([*variables, "Z"])
        limit = None
        if kind == "choice" and self.random.random() < 0.3:
            bound, limit = "", self.term(variables, 1)
        return Head(kind, target, None, condition, bound, limit)

    def head_literal(self, variables: Sequence[str]) -> Literal:
        """Generate a comparison, a test or a negated atom as the head of a rule."""
        if self.random.random() < 0.5:
            self.has_arithmetic = True
            name = self.random.choice(PREDICATES)
            atom = Term(name, (self.terms(variables, 2, 1),))
            self.has_arithmetic = False
            return Literal(self.random.choice(["not ", "not not ", "not not "]), atom)
        if self.random.random() < 0.3:
            function = Term("f", (self.terms(variables, 2, 1),))
            return Literal(self.sign(), function, "=", Term("_"))
        return self.comparison(variables)

    def rule(self) -> Rule:
        """Generate a rule."""
        variables = self.random.choice([("X",), ("X", "Y")])
        bindings: list[Variable] = []
        for i, name in enumerate(variables):
            if self.random.random() < 0.85:
                bindings.append(Variable(name))
                continue
            offset = self.random.choice(["", "+1"])
            condition = self.condition([*variables[:i], "Z"])
            weights: tuple[Term, ...] = ()
            if self.random.random() < 0.6:
                weights = tuple(self.weight() for _ in range(self.random.randint(1, 2)))
            bindings.append(Variable(name, offset, condition, weights))
        size = self.random.randint(0, 2)
        body = tuple(self.body_literal(variables) for _ in range(size))
        return Rule(tuple(bindings), self.head(variables), body)

    def program(self) -> list[Rule]:
        """Generate the rules of a program."""
        return [self.rule() for _ in range(self.random.randint(1, 4))]


def is_constructed(term: Term) -> bool:
    """Return whether a function that programs do not assign has a complex argument."""
    arguments = [argument for entry in term.pool for argument in entry]
    return any(map(is_constructed, arguments)) or any(
        argument.pool or argument.name == "g"
        for entry in term.pool
        if FUNCTIONS.get(term.name) != len(entry)
        for argument in entry
    )


def expand(node: Any) -> list[Any]:
    """Return a copy of a term or literal for each choice of entries in its pools."""
    if isinstance(node, Term):
        if not node.pool:
            return [node]
        return [
            Term(node.name, (arguments,))
            for entry in node.pool
            for arguments in product(*map(expand, entry))
        ]
    if isinstance(node, Literal):
        rights = [None] if node.right is None else expand(node.right)
        return [
            replace(node, left=left, right=right)
            for left, right in product(expand(node.left), rights)
        ]
    if isinstance(node, Count):
        # The pools in the element are expanded when it is translated.
        return [replace(node, bound=bound) for bound in expand(node.bound)]
    if isinstance(node, Head):
        targets = [None] if node.target is None else expand(node.target)
        values = [None] if node.value is None else expand(node.value)
        limits = [None] if node.limit is None else expand(node.limit)
        conditions = [node.condition]
        if node.kind == "literal":
            conditions = expand(node.condition)
        return [
            replace(node, target=target, value=value, limit=limit, condition=condition)
            for target, value, limit, condition in product(
                targets, values, limits, conditions
            )
        ]
    # The pools in a conditional literal are expanded when it is translated.
    return [node]


def split_intervals(node: Any, intervals: list[tuple[str, Term]]) -> Any:
    """Replace the intervals in a term or literal by variables, adding both to the list."""
    if isinstance(node, Literal):
        left = split_intervals(node.left, intervals)
        right = node.right and split_intervals(node.right, intervals)
        return replace(node, left=left, right=right)
    if node.name == "..":
        intervals.append((f"I{len(intervals)}", node))
        return Term(intervals[-1][0])
    return replace(
        node,
        pool=tuple(
            tuple(split_intervals(argument, intervals) for argument in entry)
            for entry in node.pool
        ),
    )


def variables_of(*terms: Term | None) -> set[str]:
    """Return the variables in the terms."""
    result: set[str] = set()
    for term in terms:
        if term is not None and term.pool:
            result |= variables_of(*chain(*term.pool))
        elif term is not None and term.name in ("X", "Y", "Z"):
            result.add(term.name)
    return result


class Translator:
    """Translate a program into plain ASP."""

    def __init__(self, rules: Iterable[Rule]) -> None:
        """Translate the rules."""
        self.numbers = count(1)
        self.rules: list[str] = ["aux0(-3..3). aux0(a)."]
        for rule in rules:
            for head, *body in product(expand(rule.head), *map(expand, rule.body)):
                self.rule(rule.variables, head, body)
        self.rules.append("aux_f(X) :- value_f(X,V).")
        for name, arity in FUNCTIONS.items():
            arguments = "".join(f"X{i}," for i in range(arity))
            self.rules.append(
                f":- value_{name}({arguments}V), value_{name}({arguments}W), V < W."
            )

    def flat(self, term: Term, atoms: list[str]) -> str:
        """Replace the functions in a term, adding the atoms for their values."""
        arguments = [self.flat(arg, atoms) for entry in term.pool for arg in entry]
        if term.name in OPERATORS:
            return f"({term.name.join(arguments)})"
        if FUNCTIONS.get(term.name) == len(arguments):
            variable = f"V{next(self.numbers)}"
            atoms.append(f"value_{term.name}({','.join([*arguments, variable])})")
            return variable
        return f"{term.name}({','.join(arguments)})" if arguments else term.name

    def positive(self, literal: Literal) -> list[str]:
        """Translate a literal without its negation."""
        atoms: list[str] = []
        left = self.flat(literal.left, atoms)
        if literal.right is None:
            return [*atoms, left]
        if literal.right.name == "_":
            return atoms
        right = self.flat(literal.right, atoms)
        return [*atoms, f"{left} {literal.relation} {right}"]

    def auxiliary(self, variables: Iterable[str], body: Iterable[str]) -> str:
        """Add an auxiliary rule and return its head."""
        names = sorted(variables)
        atom = f"aux{next(self.numbers)}({','.join(['0', *names])})"
        domain = [f"aux0({name})" for name in names]
        self.rules.append(f"{atom} :- {'; '.join([*domain, *body])}.")
        return atom

    def lifted(self, literal: Literal) -> str:
        """Translate a literal into a single one over an auxiliary predicate."""
        variables = variables_of(literal.left, literal.right)
        intervals: list[tuple[str, Term]] = []
        split = split_intervals(literal, intervals)
        if intervals and literal.sign == "not ":
            return self.negated(variables, intervals, self.positive(split))
        return f"{literal.sign}{self.auxiliary(variables, self.positive(literal))}"

    def conditional(self, literal: Literal, condition: Literal) -> str:
        """Translate a conditional literal without pools."""
        conditions = ["d(Z)", *self.literals(condition)]
        if literal.sign == "not ":
            return f"{self.lifted(literal)} : {', '.join(conditions)}"
        intervals: list[tuple[str, Term]] = []
        split = split_intervals(literal, intervals)
        for name, interval in intervals:
            conditions.append(f"{name} = {self.flat(interval, conditions)}")
        if split.right is not None and split.right.name == "_":
            # The test whether a function is defined, but not the ones in its arguments.
            arguments = [self.flat(arg, conditions) for arg in split.left.pool[0]]
            main = f"aux_{split.left.name}({','.join(arguments)})"
        else:
            *atoms, main = self.positive(split)
            conditions.extend(atoms)
        return f"{literal.sign}{main} : {', '.join(conditions)}"

    def negated(
        self,
        variables: Iterable[str],
        intervals: Sequence[tuple[str, Term]],
        body: Iterable[str],
    ) -> str:
        """Translate the negation of a body over the variables for some intervals."""
        values: list[str] = []
        for name, interval in intervals:
            values.append(f"{name} = {self.flat(interval, values)}")
        # The variables of the domain and the ones of the intervals.
        names = [*sorted(variables), *(name for name, _ in intervals)]
        atom = f"aux{next(self.numbers)}({','.join(names)})"
        domain = [f"aux0({name})" for name in sorted(variables)]
        self.rules.append(f"{atom} :- {'; '.join([*domain, *values, *body])}.")
        fails = self.auxiliary(variables, [*values, f"not {atom}"])
        nonempty = self.auxiliary(variables, values)
        return f"not {self.auxiliary(variables, [nonempty, f'not {fails}'])}"

    def literals(self, literal: Literal) -> list[str]:
        """Translate a literal in a body or condition."""
        return [self.lifted(literal)] if literal.sign else self.positive(literal)

    def elements(
        self,
        term: Term,
        condition: Literal,
        atom: str | None = None,
        suffix: str = "",
    ) -> str:
        """Translate the elements of an aggregate or choice."""
        result: list[str] = []
        for value, literal in product(expand(term), expand(condition)):
            atoms: list[str] = []
            text = self.flat(value, atoms)
            if atom is not None:
                text = f"{atom}{text})"
            literals = self.literals(literal)
            body = ", ".join(["d(Z)", *atoms, *literals])
            result.append(f"{text}{suffix} : {body}")
        return "; ".join(result)

    def body_literal(self, node: Any, variables: Sequence[str]) -> list[str]:
        """Translate a body literal."""
        if isinstance(node, Literal):
            return self.literals(node)
        if isinstance(node, Conditional):
            return [
                self.conditional(literal, condition)
                for literal in expand(node.literal)
                for condition in expand(node.condition)
            ]
        atoms: list[str] = []
        intervals: list[tuple[str, Term]] = []
        bound = self.flat(split_intervals(node.bound, intervals), atoms)
        if isinstance(node, SetCount):
            literal = node.literal
            names = sorted({"0"} | variables_of(literal.left, literal.right))
            element = f"{','.join(names)} : d(Z), {self.lifted(literal)}"
            return [f"#count{{ {element} }} {node.relation} {bound}"]
        element = self.elements(node.term, node.condition, suffix=node.suffix)
        aggregate = f"{node.function}{{ {element} }} {node.relation} {bound}"
        if not node.sign:
            return [*atoms, aggregate]
        if intervals:
            return [self.negated(variables, intervals, [*atoms, aggregate])]
        return [f"{node.sign}{self.auxiliary(variables, [*atoms, aggregate])}"]

    def violated(self, literal: Literal) -> list[str]:
        """Translate the negation of a literal in a head."""
        opposite = "not not " if literal.sign == "not " else "not "
        is_test = literal.right is not None and literal.right.name == "_"
        if literal.right is None or is_test:
            return [self.lifted(replace(literal, sign=opposite))]
        *atoms, comparison = self.positive(literal)
        return [*atoms, f"{opposite}{comparison}"]

    def rule(
        self, bindings: Sequence[Variable], head: Head, body: Sequence[Any]
    ) -> None:
        """Translate a rule without pools."""
        variables = [variable.name for variable in bindings]
        literals: list[str] = []
        for variable in bindings:
            if variable.condition is None:
                literals.append(str(variable))
                continue
            name = f"{variable.name}{variable.offset}"
            if variable.weights:
                sums = "; ".join(
                    self.elements(weight, variable.condition, suffix=",Z")
                    for weight in variable.weights
                )
                literals.append(f"{name} = #sum{{ {sums} }}{variable.bounds}")
                continue
            elements = self.elements(Term("Z"), variable.condition)
            literals.append(f"{name} = #count{{ {elements} }}")
        for node in body:
            literals.extend(self.body_literal(node, variables))
        text = ""
        if head.kind in ("tests", "tested"):
            assert head.condition is not None
            literal = head.condition
            names = sorted({"0"} | variables_of(literal.left, literal.right))
            terms = "Z" if head.kind == "tested" else ",".join(names)
            if not head.bound:
                # A choice without bounds that assigns nothing has no effect.
                return
            element = f"{terms} : d(Z), {self.lifted(literal)}"
            literals.append(f"not #count{{ {element} }}{head.bound}")
        elif head.kind == "literal":
            assert head.condition is not None
            literals.extend(self.violated(head.condition))
        elif head.kind == "atom":
            assert head.target is not None
            text = self.flat(head.target, literals)
        elif head.kind != "constraint":
            assert head.target is not None
            arguments = [str(arg) for entry in head.target.pool for arg in entry]
            atom = f"value_{head.target.name}({''.join(f'{arg},' for arg in arguments)}"
            if head.value is not None:
                text = f"{atom}{self.flat(head.value, literals)})"
            else:
                assert head.condition is not None
                value = Term("Z")
                if head.kind == "count":
                    text = f"{atom}N)"
                    elements = self.elements(value, head.condition)
                    literals.append(f"N = #count{{ {elements} }}")
                else:
                    bound = head.bound
                    if head.limit is not None:
                        bound = f" <= {self.flat(head.limit, literals)}"
                    if head.kind == "some":
                        bound = " = 1"
                        elements = self.elements(value, head.condition)
                        literals.append(f"#count{{ {elements} }} >= 1")
                    elements = self.elements(value, head.condition, atom)
                    text = f"{{ {elements} }}{bound}"
                    if head.limit is not None:
                        text = f"1 {text}"
        self.rules.append(f"{text} :- {'; '.join(literals)}.")


def random_program(seed: int) -> tuple[str, str]:
    """Return a random program and its translation into plain ASP."""
    rules = Generator(seed).program()
    domain = "d(1..2). d(a)."
    # Terms are only functions if some rule assigns them. These rules never apply.
    declarations = "f(1) := 1 :- d(0). g := 1 :- d(0). h(1,1) := 1 :- d(0)."
    return (
        "\n".join([domain, declarations, *map(str, rules)]),
        "\n".join([domain, *Translator(rules).rules]),
    )
