# Design decisions

This file lists behaviour of `funasp` that was chosen on purpose but may look like a bug,
because it differs from clingo, from the paper's wording, or from what a reader may expect.
Please check it before reporting a problem or changing the behaviour. The
[README](../README.md) describes the language for users, and the records in [adr](adr) explain
the architecture.

The main reference for the language is the paper
[Answer Set Programs with Intensional Functions and Aggregates](https://arxiv.org/abs/2612.08207).
For syntax that the paper does not cover, coherence with the paper and with clingo 6 decides.

In the examples, `f` and `g` are intensional functions, i.e., some rule assigns them.

## Negation

### Undefined terms make a negated literal true

An atom or comparison is false if one of its functions is undefined, so the literal with `not`
is true. Arithmetic operations are treated as partial functions, too. This **differs from
clingo**, which ignores instances with undefined arithmetic.

```prolog
q(1;a). p(5).
r(X) :- q(X), not p(X+1).            % r(1) and r(a); only r(1) in clingo
a :- not p(1..0).                    % a holds, since the interval is empty; not in clingo
s(X) :- q(X), not #count{ Y : p(Y) } = X+1.     % s(1) and s(a); only s(1) in clingo
```

The same holds in the conditions of aggregates, choices and conditional literals.

### Negated intervals and pools

`not p(1..2)` holds if **some** value of the interval is not in `p`, as in clingo, or if the
interval is empty. `not p(1;2)` has the same meaning. To say that no value is in `p`, write
`#false : p(1..2)`. Likewise, `not X = 1..2` holds for every `X`. This includes functions in
negated theory atoms: `not &sum{ x } <= f(1..2)` holds if `x` is greater than one of the values.

```prolog
p(1).
a :- not p(1..2).                    % a holds, because of p(2)
b :- #false : p(1..2).               % b does not hold, because of p(1)
```

The rewriting uses one auxiliary rule for each such literal. It must never copy the rule for
each value or alternative, since several literals in a body would then give exponentially many
rules.

### Variables that only occur in negated literals are local to each of them

`s :- not p(X).` is **safe** and means that there is no `X` with `p(X)`, as in the paper's
translation. Clingo rejects it. A global variable still has to be bound elsewhere:

```prolog
s :- not p(X).                       % accepted
a(X) :- q(X), not p(X,Y).            % accepted, Y is local
b :- not p(X), not q(X).             % accepted: no X is in p, and no X is in q
t(X) :- not p(X).                    % rejected as unsafe
```

In the rule for `b`, each literal has its own `X`. The same holds for a variable that only
occurs in negated literals, conditional literals and elements of aggregates, as in
`c :- not p(X), #count{ X : q(X) } = 1.`

There are four limits:

- A local variable in the bounds of an interval, as in `a(X) :- q(X), not p(X,X..Y).`, is unsafe.
- A variable that only occurs in a negated constraint of clingcon, as in
  `c :- not &sum{ a(X+1) } <= 3.`, is unsafe as well, also if `a` is an integer function.
- Literals with `not not`, except for atoms in constraints (see below), and negated aggregates bind no variables. For instance,
  `s(X) :- not not f(X) != 5.` and `r(X) :- not #count{ Y : q(Y) } = f(X).` are unsafe.
- Negated comparisons bind no variables either: `s(X) :- not X != 1.` is unsafe, while clingo
  reads it as `X = 1`. This stays so for now, but may be revisited.

This is also why the rewriting turns `not p(X)` into `#false : p(X)`. It only goes back to
`not p(X)` where the rest of the body binds `X` and no term can be undefined.

## Negated atoms in heads

A negated atom in a head has the same meaning as its negation in the body: `not not p(f).` stands
for `:- not p(f).` and `not p(f).` for `:- not not p(f).` So `not not p(f).` requires `f` to be
defined. This also holds for undefined arithmetic and empty intervals, where it **differs from
clingo**, as `not p(X+1)` does in a body:

```prolog
q(1;a). p(2).
not not p(X+1) :- q(X).              % no answer set because of X = a; one in clingo
not p(X+1) :- q(X), X != 1.          % no effect, as in clingo
not not p(X).                        % some X is in p, like :- not p(X).; unsafe in clingo
```

The function in `not p(f(X)).` binds `X`, so the one in `:- not not p(f(X)).` does, too. This only
holds for atoms in constraints and weak constraints, which derive nothing. For instance,
`a(X) :- not not p(f(X)).` is unsafe. Binding `X` by `f(X)` in every rule would change answer sets:
`f := 1 :- not not p(f).` with `p(1)` has the answer sets `f=1` and `f` undefined, but the former
would be lost if the rule required `f` to be defined already.

This is only about atoms. Comparisons follow the next section.

## Comparisons in heads

### A comparison is a test and never assigns a value

Only `:=` assigns values. As the whole head, a comparison like `f = 1.` is a constraint that is
**only imposed if `f` is defined**. This also holds for `f != 1.`, `f < 1.`, `not not f = 1.`
and `not not f != 1.`
The head `f = _.` is an exception: it requires `f` to be defined, like `not not f = _.`

```prolog
{ f := 1..2 }.
f = 1.                               % two answer sets: f=1, and f undefined
```

With `f = _.` instead, the two answer sets are `f=1` and `f=2`. To require that `f` is defined
and equal to 1, write `:- not f = 1.`

### In choices and head aggregates, a comparison with an undefined function is false

`{ f = 2; f = 3 } = 1.` counts the comparisons that hold and assigns nothing. The rewriting moves
the comparison to the condition: `{ f(X) = 1 : q(X) }` becomes
`{ (X,) = (X,) : q(X), f(X) = 1 }`, where the tuple keeps the count right.

### Functions in disjunctive heads are rejected

Assigned functions are not allowed in disjunctions, nor in conditional literals in heads, which
clingo treats as disjunctions. The paper does not cover them, and their meaning is not decided.
Move the function to the body: `p(Y) | q :- f = Y.`

## Conditional literals in bodies

Without negation, conditional literals follow clingo 6. Each function or arithmetic operation
in the main literal becomes a variable that is equated with it in the condition, so
`p(f(X)) : q(X)` stands for `p(Y) : q(X), f(X) = Y`. Hence, **nothing is required where the term
is undefined** or an interval is empty. This includes comparisons, but not the test `f(X) = _`:

```prolog
q(1..2). p(1). f(1) := 1.            % f(2) is undefined
a :- p(f(X)) : q(X).                 % a holds
b :- f(X) = 1 : q(X).                % b holds
c :- f(X) = _ : q(X).                % c does not hold
```

Functions in the main literal are **experimental**. This behaviour is no promise for future
releases and may be reconsidered.

## Set aggregates

A set aggregate is an abbreviation of a `#count` with the tuples that clingo gives it: the term
for an atom, and the variables for a comparison. So atoms are counted by the *value* of a
function, also under `not`, and comparisons by their variables. A pool does not change this:
`{ X != (3;4) : q(X) }` counts each `X` at most once.

```prolog
f(1;2) := 5. p(5). q(1..3).          % f(3) is undefined
n(N) :- N = { p(f(X)) : q(X) }.      % n(1), since p(5) counts once
m(N) :- N = { f(X) != 9 : q(X) }.    % m(2), for X=1 and X=2
k(N) :- N = { not p(f(X)+1) : q(X) }.          % k(1), for p(6); X=3 has no tuple
l(N) :- N = #count{ X : not p(f(X)+1), q(X) }. % l(3), since the tuples are explicit
```

## Assignments with `#some`

- `f(X) := #some{ ... }` leaves `f(X)` undefined if there is no candidate, while
  `{ f(X) := ... } = 1` has no answer set then.
- A pool or interval on the left stands for several functions, each with its own value:
  `f(1..2) := #some{1;2}.` has four answer sets.
- If an argument on the left is undefined, as in `f(X+1) := #some{1;2} :- d(X).` for a symbol
  `X`, nothing is assigned.
- `f := #some{ X,Y : p(X,Y) }.` assigns the tuple `(X,Y)`, while the paper assigns `X`.

## Constraints with clingcon

- Assigned functions must be declared with `&int { f\1 }.` to be used in a constraint. Terms that
  no rule assigns are variables of clingcon and must not be declared.
- A declared function gets its value only from rules. If no rule assigns it, it is undefined.
  The message about this is `info` and not `warning`, because the program is valid.
- Assigning a value that is not an integer to a declared function has no effect.
- If a function outside of a condition is undefined, a constraint is false in a body, true under
  `not`, and not imposed in a head. An element with an undefined function and a condition is left
  out, as in `#sum`.
- `&sum{ x : not p(1..2) }` counts `x` once for each value that is not in `p`, as clingcon does
  and as the pool `not p(1;2)` does. If the interval is empty, `x` counts once.

## A program's own theory atoms

A pool of argument lists in the name stands for several atoms, as in clingo and as for other
atoms: `a :- &p(1;2) { x }.` stands for two rules, and `not &p(1;2) { x }` holds if one of the
atoms does not. Constraints of clingcon have no arguments, so that pools are rejected there, as
in `&sum(1;2) { x } <= 3`.

## The option `--prefix-fun`

Any prefix is accepted, also one like `f` that collides with predicates of the program. Avoiding
collisions is the responsibility of the user. Do not add a check, and do not remove the option.

## Rewriting

- **Uniqueness constraints** use an auxiliary atom `MDF_f(X)`, "`f(X)` may be defined", which
  each rule assigning `f(X)` derives. They differ from the form in the paper but have the same
  answer sets. With `Ff(X,_)`, clasp restarts its search once per `X`.
- **Grounding time** matters as well as the number of ground rules, because more rules can still
  ground faster if they need fewer joins. Measure both before changing a rewriting. For this
  reason, body literals that an auxiliary rule needs are copied if there is only one, and share an
  auxiliary atom only in the cases described in [CLAUDE.md](../CLAUDE.md).

## Fixed bugs in other projects

`funasp` requires clingo-funasp 6.0.0.post32. Earlier builds have bugs that give wrong
answer sets, also for programs without functions. `funasp` contains no workarounds for them.

- Up to 6.0.0.post31, `not not p(X*X)` was never satisfied. For the same reason, clingo treated
  `not p(X*X)` as true in a disjunctive head.
- Up to 6.0.0.post30, some programs with constraints over `#count` had extra answer sets, in which
  atoms only support each other. This was a
  [bug in clasp](https://github.com/potassco/clasp/issues/147).
