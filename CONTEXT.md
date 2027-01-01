# funasp

The domain language of **funasp** — an extension of Answer Set Programming with
intensional functions and aggregates. Terms are anchored on the paper
*"Answer Set Programs with Intensional Functions and Aggregates"*
([arXiv 2612.08207](https://arxiv.org/abs/2612.08207); `references/funasp.pdf` is an
earlier version); the code's own names for the same concepts are listed
under `_Avoid_`.

## Language

### Functions

**Intensional function**:
A function whose values the programmer defines with rules (via assignments), the
way predicates are defined — not a built-in arithmetic or Herbrand
(term-constructor) function. May be partial and may be nested.
_Avoid_: evaluable function

**Rigid partial function**:
The semantics funasp gives every intensional function: a partial function that
is *rigid* — across the "here" and "there" worlds of the underlying
Here-and-There logic the here-world may leave a value undefined but may not
assign a different one. The same objects as an intensional function, named for
their logical reading.

**Extensional**:
A predicate or function *not* defined by program rules — built-ins and input
data. The complement of intensional.

**Undefined**:
The state of an intensional function at arguments where it has no value. `f(t)=v`
holds only when `f(t)` is defined and equals `v`, so `not f(t)=_` means "`f(t)`
is undefined" — making undefinedness observable and non-monotonic. Arithmetic
operations like `a+1` and empty intervals like `1..0` are undefined, too, and make a
negated literal true.

**Integer function**:
An intensional function declared with `&int { f\1 }.`, which can be used in the
constraints of clingcon. Values that are not integers are ignored.
_Avoid_: integer variable, which is a variable of clingcon like `start(a)` that no rule
assigns

### Variables

**Local variable**:
A variable that only occurs in scopes of their own: elements of aggregates or choices,
conditional literals, and body literals `not A` where `A` is an atom or a comparison. It
is local to each of them, so equal names in two scopes are different variables. In
`s :- not p(X).`, `X` is local, so the rule is safe and means "there is no `X` with
`p(X)`". Likewise, `s :- not p(X), not q(X).` means "there is no `X` with `p(X)` and no
`X` with `q(X)`".
_Avoid_: unsafe variable

**Global variable**:
Any other variable, i.e., one that also occurs outside of these scopes, e.g., in a
positive literal, in the head, or in the bound of an aggregate. It has the same value in
the whole rule and must be bound by the rule, e.g., by a positive atom or as an argument of
a function outside of `not`.

### Assignments and rules

**Assignment**:
A rule head `f(t) := t'` that defines the value of intensional function `f` at
arguments `t` to be `t'`. Contrast a body *equation* `f(t) = t'`, which tests a
value rather than defining one. An equation in a head is a test as well.

**Some-choice rule**:
A choice rule `f(t) := #some{...}` that gives `f(t)` one value from the
candidates if any exist and otherwise leaves `f(t)` undefined (staying
satisfiable).

**Braced-choice rule**:
A choice rule `l { Hd : ... } u` with optional bounds, in a syntax close to
regular ASP; `1{ f(t) := C : ... }` forces `f(t)` total and is unsatisfiable on
an empty candidate set — the key contrast with a some-choice rule.

**Aggregate assignment**:
An assignment whose right-hand side is an aggregate, e.g. `f(t) := #sum{X:p(X)}`,
defining the function value as the aggregate result.

### Programs and translation

**Answer set**:
A stable model of a funasp program, projected onto its predicate atoms `p(t)`
and function facts `f(t)=t'`. On function-free programs, it coincides with clingo's
except where a negated literal has undefined arithmetic or an empty interval. Some
programs that clingo rejects as unsafe are accepted, and the other way around (see
[design decisions](docs/design-decisions.md)).

**Plain program**:
A program in normal form where every intensional-function symbol appears only as
the left side of an assignment or equation, with no functions nested inside — the
form that can be flattened.

**Rough occurrence**:
A function term `f(t)` that is *not* the left side of an assignment or equation
(a nested or embedded use). A program is plain exactly when it has none; the code
calls removing them *unnesting*.

**Flattening**:
The translation of a plain program into a regular, function-free ASP program,
replacing each function `f/k` with a predicate `pf/(k+1)` plus a uniqueness
constraint; answer sets correspond one-to-one.

**Uniqueness constraint**:
The per-function constraint flattening adds to forbid two values for the same
arguments (`⊥ :- pf(X,Y), #count{Z:pf(X,Z)}>1`), enforcing functionality. The code
replaces `pf(X,Y)` by an auxiliary atom, see *may be defined*.
_Avoid_: functionality constraint

**May be defined** (`MDF_f(X)` in the code):
An auxiliary atom that holds if the body of some rule assigning `f(X)` holds, even if
the rule is a choice.

**Surely defined** (`SDF_f(X)` in the code):
An auxiliary atom that holds if some rule certainly gives `f(X)` a value.
