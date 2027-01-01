# Funasp = Clingo + intensional functions

System `funasp` extends [clingo 6](https://github.com/potassco/clingo/tree/wip-20) with intensional functions that can be defined by the user. The main addition to the syntax are assignment rules.
The following is an example of an encoding of the graph coloring problem in `funasp`:
```prolog
color(X) := #some{r;g;b} :- country(X).
:- neighbor(C,D), color(C)=color(D).
```
More examples can be found in the folder `examples`.


## Funasp installation

Funasp requires `python 3.13` or later and can be installed using `pip`.
```bash
pip install funasp
funasp examples/family.lp
```

## Language

`funasp` extends the language of clingo with *intensional functions* —
functions whose values are defined by the rules of the program. Function names
must start with a lowercase letter (as ordinary functions do). The language is described in the paper
[Answer Set Programs with Intensional Functions and Aggregates](https://arxiv.org/abs/2612.08207).

Programs without such functions work as in clingo, with few exceptions that concern
[negated literals](#functions-in-rule-bodies). The file
[docs/design-decisions.md](https://github.com/krr-uno/funasp/blob/main/docs/design-decisions.md) lists the behaviour that was chosen on
purpose but may be unexpected, including the differences from clingo.

### Assignment rules

The headline construct is the **assignment rule**, which defines the value of a
function. The general form is `f(t1,...,tn) := v :- Body.`, read as "the value of
`f(t1,...,tn)` is `v` whenever `Body` holds".

```prolog
father(cain) := adam.
x := 2 :- a.
fibo(X) := fibo(X-1) + fibo(X-2) :- number(X), X>1.
```

The function value is unique: for each tuple of arguments it takes at most one
value. Defining two different values for the same arguments is unsatisfiable.

### `#some` assignments

Nondeterministic assignments can be specified by
`#some{ ... }` choice rules.
```prolog
color(X) := #some{r;g;b} :- country(X).        % each country gets one color
cell(X,Y) := #some{1..9} :- X=0..8, Y=0..8.    % each cell gets one digit
next(X) := #some{ Y : edge(X,Y) } :- vertex(X).
```
A `#some{ ... }` choice rule states that **exactly one** value from its set is nondeterministically assigned to the function, if its set is non-empty. Otherwise, the function is undefined.
A pool or interval on the left stands for several functions, each of which gets its own value.
For instance, `cell(0..8,0..8) := #some{1..9}.` assigns one digit to each cell.

### Choice assignments

Alternatively, we can use the usual syntax of choice rules in clingo. Wrapping the head in braces turns the assignment into a *choice*: the function
may take the value or be left undefined.

```prolog
{ usedcoins(V) := 1..N } :- coins(V)=N.        % optionally assign a value in 1..N
```

Choice assignments combine with cardinality bounds, exactly as clingo choice
rules do, to force a function to be defined. Unlike with `#some`, there is no answer set
if there are no candidates:

```prolog
{ king(C) := X : citizen(X,C) } = 1 :- monarchy(C).
1 { move_to(B,T+1) := L : clear(B,T), location(L), L!=B } 1 :- step(T).
```

### Aggregate assignments

The value of a function can be defined by an aggregate (`#count`, `#sum`,
`#min`, `#max`):

```prolog
intersection_count := #count{ X : p(X), q(X), r(X) }.
n_orphan := #count{ X : orphan(X) }.
controller(C3) := C1 :- company(C1), company(C3),
                        #sum{ controlsStk(C1,C2,C3), C2 } > 50.
```



### Functions in rule bodies

Intensional functions can be used as **terms** anywhere in a body, and may be
nested inside other functions or arithmetic:

```prolog
:- neighbor(C,D), color(C)=color(D).       % compare two function values
visited(next(start)).                       % nested function term
:- on(B,last) != goal(B).                  % inequality between values
```

The comparison `f(t)=_` tests whether `f(t)` is defined, and combines with
negation:

```prolog
block(B) :- on(B,0)=_.                                  % on(B,0) is defined
orphan(X) :- person(X), not father(X)=_, not mother(X)=_.
```

A negated literal holds if one of its functions is undefined. This is also the
case in the conditions of aggregates, choices and conditional literals:

```prolog
n := #count{ X : person(X), not rich(father(X)) }.      % counts X without a father too
```

In a body, a variable that only occurs in negated literals is local to each of them. Clingo
rejects such variables as unsafe:

```prolog
free(X) :- room(X), not booked(X,Y).                    % there is no Y with booked(X,Y)
idle :- not booked(X,Y), not cleaned(X).                % nothing is booked, nothing is cleaned
```

Arithmetic operations are partial functions, too: `not p(X+1)` holds if `X` is not
a number. Clingo ignores such an `X` instead. The same applies to the bounds of negated
aggregates, as in `not #count{ Y : p(Y) } = X+1`.

As in clingo, `not p(1..2)` and `not p(1;2)` hold if **some** of the values is not in `p`.
Unlike in clingo, `not p(1..X)` also holds if the interval is empty. To say that none of the
values is in `p`, write `#false : p(1..2)`.

Functions in the main literal of a conditional literal are experimental, and their
meaning may change in future releases. Currently, FunASP treats them like clingo treats
arithmetic: `p(f(X)) : q(X)` stands for `p(Y) : q(X), f(X) = Y`. Hence, without negation,
nothing is required where a function or an arithmetic operation is undefined or an
interval is empty. Add the test `f(X) = _` to require that the function is defined:

```prolog
ok :- rich(father(X)) : person(X).                      % each father is rich
ok :- rich(father(X)) : person(X);                      % ... and
      father(X) = _   : person(X).                      % each person has a father
```

### Comparisons in rule heads

A comparison like `f(t) = 1` in a head is a test and never assigns a value, unlike
`f(t) := 1`. As the whole head, it is a constraint that is only imposed if its functions
are defined. This also holds for other relations, with or without `not` or `not not`.
The test `f(t) = _` is an exception, since it requires `f(t)` to be defined:

```prolog
color(a) = red.                                         % color(a) is red or undefined
color(a) = _.                                           % color(a) must be defined
```

To require that `color(a)` is defined and `red`, write `:- not color(a) = red.`

In contrast, a negated atom in a head means the same as its negation in the body. So
`not not warm(color(a)).` stands for `:- not warm(color(a)).` and requires `color(a)` to be defined.

In a choice or an aggregate, comparisons with undefined functions are false:

```prolog
{ color(X) = red : country(X) } = 2.                    % exactly two countries are red
```

Intensional functions are not allowed in disjunctions, nor in conditional literals in heads.
Move them to the body instead, as in `p(Y) | q :- f(a) = Y.`

### Showing functions

The `#show` directive with a function signature `f\n` (the paper's notation)
selects the functions to show:

```prolog
#show color\1.
#show intersection_count\0.
```

In contrast, `#show color(fr).` shows the value of `color(fr)` as a term, since functions are
evaluated in directives, too.

Shown functions are printed below the atoms, like the values of variables in
clingcon:

```console
$ funasp examples/family.lp
...
Answer: 1 (Time: 0.007s)
female(eve) male(adam) orphan(adam) orphan(eve) person(abel) person(adam) person(cain) person(eve)
Assignment:
father(abel)=adam father(cain)=adam mother(abel)=eve mother(cain)=eve n_orphan=2
SATISFIABLE
...
```

The option `--out-assign` changes the format. For example,
`--out-assign='Values:,__csp/2:%0 := %1'` prints `f(t) := v` below the caption
`Values:`. With `--outf=2`, the JSON output contains terms `__csp(f(t),v)`.

### The option `--prefix-fun`

`funasp` translates each function into a predicate whose name has the prefix `F`, which is
visible with `--mode=rewrite`. The option `--prefix-fun` changes this prefix. Any prefix is
accepted, so it is up to you to choose one that does not collide with the predicates of your
program.

### Constraints over integers with clingcon

funasp accepts the constraints of [clingcon](https://docs.potassco.org/clingcon/)
if its Python package is installed. Functions of funasp can be used in them:

```prolog
&int { duration\1 }.                                 % the values are integers
duration(a) := 3.
duration(b) := duration(a)+1.
&dom { 0..20 } = start(T) :- task(T).                % start(a) and start(b) are
&sum { start(T); duration(T) } <= end :- task(T).    % integer variables of clingcon
&minimize { end }.
late(T) :- task(T), &sum { start(T) } >= 3.
```

A term over a function that some rule assigns, like `duration(T)`, stands for the
value of the function. Any other term, like `start(T)`, is the name of a variable
of clingcon.

Functions must be declared as integer functions to be used in a constraint, with a
statement like `&int { f\1, g\2 }.`:

- Only functions that rules assign need a declaration, and only if they do not just occur
  in arguments, like `g` in `f(g(X))`, or in conditions.
- Do not declare variables of clingcon: a declared function gets its value only from
  rules. Without a rule it is undefined, and clingcon no longer chooses its value.
  `funasp` prints an info message for such functions.
- The declaration holds for the whole program. Assigning another value to an integer
  function has no effect: `f(X) := Y :- p(X,Y).` ignores each `Y` that is not an integer.

Variables always have a value, but functions can be undefined:

- In an element with a condition, like `&sum { duration(T)*x(T) : task(T) } <= 9`, the
  elements with an undefined function are left out, as in `#sum`.
- `&sum { x : not p(1..2) }` counts `x` once for each value that is not in `p`, as in
  clingcon.
- Otherwise, a constraint in a body is false and a constraint in a head is not
  imposed if a function in it is undefined, as for the comparison `duration(T) <= 9`.
- The same holds for undefined arithmetic in the name of a variable, like `start(T+1)`
  if `T` is not a number.

The values of the variables are printed together with the functions, and the
options of clingcon are available (`funasp --help=3`). The values cannot be used
outside of constraints: write `&sum { start(a) } < start(b)` and not
`start(a) < start(b)`. As in clingcon, conditions in `&dom`, `&nsum`, `&distinct`, and
`&disjoint` must not depend on the solution, so functions defined by choices cannot
be used in elements with conditions there. They cannot be used in `&show` at all, also
without a condition: `&show { x(f) }.` fails for `{ f := 1..2 }.` The right side of `&dom`
has to be the name of a variable and not a function that rules assign. See
[scheduling.lp](https://github.com/krr-uno/funasp/blob/main/examples/constraints/scheduling.lp) for a complete example. The folder
[examples/constraints](https://github.com/krr-uno/funasp/tree/main/examples/constraints) has more, some of them adapted from
clingcon.

The version of clingcon for clingo 6 is only available on TestPyPI. Install it
without its dependencies:

```bash
pip install --no-deps --index-url https://test.pypi.org/simple/ clingcon==5.3.0.post18
```

Without `--no-deps`, pip also installs the package `clingo`, whose library file overwrites
the one of `clingo-funasp`, so that funasp no longer has its own parser.

More examples covering each of these constructs can be found in the `examples`
folder.
