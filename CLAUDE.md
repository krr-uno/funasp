# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this is

`funasp` extends **clingo 6** with intensional functions defined by the user. The headline syntax is the assignment rule:

```prolog
f(t1) := t2 :- Body.                 % deterministic assignment
{ f(t1) := t2 } :- Body.             % choice assignment
f(t1) := #sum{ X : p(X) } :- Body.   % aggregate assignment
color(X) := #some{r;g;b} :- country(X).
```

funasp parses this superset of the ASP language with the `clingo_funasp` parser, rewrites the function-specific constructs into semantically correct plain ASP, then hands them to clingo to ground and solve. Models are printed back with the function syntax restored.

## Deliberate behaviour (read before reporting or fixing a bug)

The main reference for the language is the [paper](https://arxiv.org/abs/2612.08207). For syntax that it does not cover, coherence with the paper and with clingo 6 decides. Jorge has decided several cases that look like bugs but are not. [docs/design-decisions.md](docs/design-decisions.md) lists them with examples; keep it up to date when a decision is made or changed. In short:

- **Undefined terms:** `not l` is true if `l` has an undefined function or undefined arithmetic, including empty intervals (`not p(1..0)`) and the bounds of negated aggregates. Clingo differs.
- **Negated intervals and pools:** `not p(1..2)` holds if some value is not in `p`. Never copy a rule once per value.
- **Local variables:** `s :- not p(X).` is safe, unlike in clingo. In `s :- not p(X), not q(X).`, each literal has its own `X`. In contrast, `c :- not &sum{ a(X+1) } <= 3.` is unsafe.
- **Negated atoms in heads:** `not not p(f).` means `:- not p(f).`, so `f` must be defined. This also covers undefined arithmetic, unlike in clingo.
- **Comparisons in heads:** `f = 1.` is only imposed if `f` is defined, and never assigns a value. `f = _.` requires `f` to be defined. In choices and head aggregates, comparisons with undefined functions are false.
- **Disjunctions:** intensional functions are rejected there.
- **Conditional literals:** without negation, `p(t) : q(X)` stands for `p(Y) : q(X), Y = t` in bodies, as in clingo 6, so it holds if `t` is undefined. This includes `f(X) = 1 : q(X)`, but not the test `f(X) = _ : q(X)`. Functions in the main literal are experimental.
- **Constraints of clingcon:** `&sum{ x : not p(1..2) }` counts `x` once per value. A function declared with `&int` that no rule assigns is undefined and only causes an `info` message.
- **`--prefix-fun`:** any prefix is accepted, also ones like `f` that collide with the user's predicates.

## The FASP encoding (key to everything)

The `clingo_funasp` parser desugars assignments **at parse time** into ordinary clingo AST using a name-prefix encoding (purely syntactic — no semantics):

| FASP source | Parsed as |
|---|---|
| `f(t) := v :- B.` | `Ff(t,v) :- B.` — `F`-prefixed atom, value appended as last argument |
| `{ a := 1 } :- B.` | `{ Fa(1) } :- B.` (`HeadSetAggregate`) |
| `f(X) := #agg{…} :- B.` | `Ff(X) = #agg{…} :- B.` (`HeadAggregate` left guard, **no** value slot) |
| `c(X) := #some{…} :- B.` | `FSc(X) = #sum{…} :- B.` (**`FS`** prefix marks `#some`) |
| `#show p\1.` | `#show Fp/2.` (arity+1); `#show p/1.` stays a predicate signature |
| body occurrences | **untouched** — `b :- a = 1.` keeps the plain comparison |

The encoding is unambiguous because user-written function names cannot start with an uppercase letter. The predicate `f/1` is unrelated to the function `f\1`, and `-f(X)` is a unary minus in the AST, but still an atom if it occurs as a literal (`positive_atom`). External functions like `@f(X)` are computed by scripts and are never intensional, even if a rule assigns `f(X)`. The semantic work (unnesting, uniqueness constraints, `#some` semantics, body equalities) is done by `funasp/ast/_rewritings/` — grounding the parsed output directly gives wrong answers.

## Environment

Requires **Python ≥ 3.13** and **clingo-funasp** (a clingo 6 fork with the FASP parser, from PyPI). `envs/requirements.txt` and `pyproject.toml` pin the same build of it, since the parser may change between builds. Setup (conda):

```bash
conda create -n funasp python=3.14
conda activate funasp
pip install -r envs/requirements.txt
pip install -e .
funasp examples/family.lp
```

## Build, test, lint

All dev tasks run through **nox**, configured with `default_venv_backend = None` so sessions run in the *current* env (no fresh venv, no auto-install):

| Command | What it does |
|---|---|
| `nox -s test` | Unit tests + **100% coverage** check; excludes the slow `tests/test_app.py` |
| `nox -s ftest` | Fast tests only — also excludes the integration tests (`test_app_patch.py`, `test_control.py`) |
| `nox -s slow_test` | Full suite via `unittest discover`, including integration tests |
| `nox -s typecheck` | `mypy --strict` on the `funasp` package |
| `nox -s format` | autoflake + isort (black profile) + black, in-place; pass `-- check` to only diff |
| `nox -s lint` | pylint on `funasp` |

Default sessions are `typecheck, test, format` locally and `typecheck, slow_test, format` in CI.

Run a single test file directly with unittest:

```bash
python -m unittest tests.rewriting.test_integration -v
# or a single test case:
python -m unittest tests.rewriting.test_integration.TestRewriteStatements.test_fibo -v
```

**100% line coverage on `funasp/` is enforced** (`--fail-under=100`). New code paths need tests; use `# pragma: no cover` / `nocoverage` for genuinely unreachable lines (`assert` lines are already excluded).

## Architecture

The pipeline is **parse → rewrite → clingo ground/solve → print**. Three entry layers:

- `funasp/__main__.py` — CLI entry point (`funasp` script). Validates Python/clingo versions, then calls `app.main`.
- `funasp/app.py` — `FaspApp(clingo.app.App)`. Registers funasp CLI flags (`--prefix-fun`), drives parse + solve, and formats errors. The exit code is 65 if parsing or rewriting fails, as in clingo. `fasp_main` wraps everything in a `funasp.core.Library` context.
- `funasp/control.py` — `Control`, the funasp-aware analogue of `clingo.Control`. `parse_files`/`parse_string` call the `funasp.ast` parse wrappers + the rewrite pipeline and `join` the resulting clingo AST into the underlying clingo control. Also retains the rewritten program string of all parse calls (`get_rewritten_program`, shown in clingo's Rewrite mode).

Parsing itself is `funasp.ast.parse_string`/`parse_files`: thin wrappers over the callback-based `clingo_funasp.ast.parse_string`/`parse_files` that return a `list[funasp.ast.Statement]` and convert errors into `ParsingException` with `SyntacticError` locations. `funasp.ast.Statement` is a small dataclass bundling each parsed statement's `original` clingo AST with the `rewritten` clingo statements it expands to (`rewritten` starts as `[original]`); the rewrite pipeline fills `rewritten` in place.

### The rewrite pipeline (the core of the project)

`funasp/ast/_rewritings/` turns the parser's syntactic F-encoding into a semantically correct program. Everything is orchestrated by **`rewrite_statements(context, statements)`** in `_rewritings/__init__.py` — read this first; it is the spine of the system. It has three passes over plain clingo statements. The second one can only start after the first one has seen all statements, since it needs to know all intensional functions. The third one needs to know which functions are surely defined, which the second one finds out:

Facts over numbers and strings, like `edge(1,2).`, skip all steps, since large instances consist of them.

1. Per statement: `move_negated_heads` (`negated_heads.py`, `not not p(f) :- B` → `:- B, not p(f)` and `not p(f) :- B` → `:- B, not not p(f)`) → `expand_pools` (`pools.py`, `p(f;2).` → `p(f). p(2).`, so that `p(2)` does not depend on `f`; all pools are expanded as in clingo, except for the ones in negated literals and in the bounds of negated aggregates, which pass 2 replaces, so that the number of rules does not grow exponentially, and for the ones in elements of set aggregates and choices with a comparison, which clingo counts only once for all alternatives) → `rewrite_some_assignments` (`some_assignments.py`, `FS` aggregate → choice `= 1` + `#count ≥ 1` body; an empty `#some{}` is `#some{ 0 : #false }`) → `rewrite_assignment_aggregates` (`aggregates.py`, `Ff(X) = #agg{…}` → `Ff(X,W)` head + body aggregate) → `rewrite_negated_body_literals` (`negated_literals.py`, `not l` → `#false : l`, also in directives, except for literals with an interval or pool), collecting intensional-function signatures (`collect_intensional_function_signatures` in `collectors.py`, from prefixed head atoms: arity−1). All pass-1 steps detect the parser's hardcoded `F`/`FS` directly. At the end, `rename_program_parameters` (`program_parameters.py`) gives parameters of `#program` parts that have the name of a function another name, so that `f` still means the function in the part. Then `ProgramParts` (`program_parts.py`) describes the program: its sections, i.e., the statements below each `#program` directive, the part that each section belongs to, and the functions that each part assigns with their predicates `MDF_f`. The other passes go through the sections and only read this description.
2. Per statement: `bind_some_arguments` (`some_assignments.py`, arguments of `#some` assignments that may be undefined or have several values, `f(X+1) := #some{…}` → `ARG = X+1` in the body; variables of the function that the body does not bind get `X = X`, so that clingo reports them as unsafe) → `check_constraints` and `restrict_integer_functions` (`integer_functions.py`, see below) → `unnest_statement` (`unnesting.py` driver + `literals.py` term logic: nested intensional `f(t)` → fresh `FUN` var + `f(t)=FUN` comparison, placed in the scope of its literal: body of the rule or directive (`#show`, `#project`, `#external`, `#heuristic`, `#edge`), or the condition for conditional literals and aggregate elements; `share_variables` (`shared_variables.py`) then keeps one variable for equal terms, `p(f(X)), q(f(X))` → `p(FUN), q(FUN), f(X)=FUN`, since clingo would otherwise ground the rule for all pairs of values; the variables of the body are also used in aggregate elements, conditional literals and theory atoms, `f(X) = Y` in the program makes `Y` that variable, and terms that may have several values, like `f(1..2)`, `f(_)` or `f(@g)`, are left alone; negated literals, and the bounds of negated aggregates, keep their functions for the next step; in a set aggregate or choice, a comparison without negation moves to the condition, `{ f(X)=1 : q(X) }` → `{ (X,)=(X,) : q(X), f(X)=1 }`, so that it assigns nothing and counts by its variables as in clingo; intensional functions anywhere in a disjunctive head, including conditional literals in heads, are rejected with a `RewritingException`) → `lift_negated_conditions` (`negated_conditions.py`, `not p(f(X))` in a condition or as the main literal of a head-aggregate element → `not AUXi(X)` plus the rule `AUXi(X) :- p(f(X)).`, only if the literal contains a nested intensional function or, if singly negated, an arithmetic term that may be undefined like `X+1`; also for doubly negated literals directly in a rule, but not for atoms in constraints and weak constraints, where unnesting gives `not not p(f(X))` → `f(X)=FUN, not not p(FUN)` binds `X` (in other rules, this equation could be circular, as in `f := 1 :- not not p(f).`), for negated aggregates with an intensional function or undefined arithmetic in their bounds, and for negated comparisons that a set aggregate or choice ranges over; each new rule is unnested itself; a pool in such an element, `{ X != (3;4) : q(X) }`, becomes `{ (X,)=(X,) : AUXi(X) }` with one rule for `AUXi(X)` per alternative; if the program has conditional literals in heads, a literal like `#false : r(X+1)` in a body, which `simplify_negated_literals` cannot turn back into `not`, becomes `not AUXi(X)`, since clingo treats the former as a positive dependency; a negated literal with an interval in a body or condition, `not p(1..X)`, holds if some value is not in `p`, as in clingo, or if there is no value: it becomes `not AUXi(X)` with `AUXi(X) :- _=(1..X,), p(Y) : Y=1..X.`, a single rule, so that several such literals do not multiply the rules; the outer interval of `not p(f(1..2)..3)` is replaced in the rule for the inner one; in a theory atom, whose equal elements clingcon adds up, the literal becomes `AUXi(X,Y)` with `AUXi(X,Y) :- Y=1..X, not p(Y).`, which holds once for each value; in a body, `X` is local in `not p(X,1..2)`, as in `not p(X)`; likewise, `not p(1;X)` becomes `not AUXi(X)` with `AUXi(X) :- p(1), p(X).`, and the bounds of negated aggregates are treated in the same way; if an aggregate of the body binds a variable of such a literal, as in `a(N) :- N = #count{...}, not p(N..N+1).`, the aggregate moves to a rule `AUXi(N) :- N = #count{...}.` and `AUXi(N)` replaces it in the statement as well, so that it is grounded only once; non-negated conditional body literals are left to clingo, see below; `Model` hides `AUXi` atoms) → `derive_assigned_terms` (`assigned_terms.py`, each rule assigning `f(X)` is accompanied by `MDF_f(X) :- Body.`, i.e. `f(X)` may be defined, which binds the arguments in the uniqueness constraint; `Ff(X,_)` would make clasp guess whether `f(X)` is defined and restart the search for each `X`; if only a function in the value, in the bounds of a choice or in the tuple of a head aggregate binds a variable, as in `h(X) := f(X).` or `{ h(X) := 1 } = f(X).`, the rule is `MDF_h(X) :- MDF_f(X).`, and likewise for `h(X) := Y :- f(X) = Y, Y > 0.`, where literals over the value are left out; bodies with several literals get an atom `AUXi` of their own, so that they are grounded once; equations and aggregates that only compute the assigned value are left out: `f(X) := #sum{…} :- q(X).` and `f(X) := g(X) :- q(X).` give `MDF_f(X) :- q(X).`, except for equations that join other literals, as in `f(X,Y) := g(X,Y) :- d(X), d(Y).`, or without which a variable of a negated literal would become local). It also records which rules surely assign a function. At the end, `analyze_definedness` (`guarantees.py`) evaluates this record for each part.
3. Per statement: `rename_prefixes` (`prefixes.py`, applies `--prefix-fun` by renaming the parser's hardcoded `F`/`FS`) → `prefix_comparisons` (`comparisons.py`, intensional `f(t)=v` → `Ff(t,v)`) → `rewrite_theory_atoms` (`theory_atoms.py`, clingcon's own rewriting) → `simplify_negated_literals` (`simplified_negation.py`, `#false : p(X)` → `not p(X)` if the rest of the body binds `X` and no term of `p(X)` can be undefined, since clingo grounds conditional literals with more rules and atoms) → clingo's own `ast.rewrite_statement`. Finally, `part_statements` (`constraints.py`) appends one uniqueness constraint `:- MDF_f(X…), 1 < #count{V: Ff(X…,V)}.` per intensional function to every program part that assigns it, since a constraint only takes effect if its part is grounded. If the program tests whether `f(X)` is defined, as in `p(X) :- f(X) = _.`, `definedness_rules` (`guarantees.py`) also adds `SDF_f(X) :- Body.` for the rules of a part that surely assign `f(X)` (choices of at least one value whose bounds are surely defined, and rules like `f(X) := g(X).` if `g(X)` is surely defined) and the redundant constraint `:- SDF_f(X), not Ff(X,_).`, so that clasp does not guess it. For complete programs (`RewriteContext(is_complete=True)`, set by `FaspApp`), it also adds `:- Ff(X,_), not MDF_f(X).` for tested functions that depend on a choice, so that clasp derives the body from `f(X)` being defined. `SDF_f` must not appear elsewhere: later grounding steps may define more terms.

The rule of an auxiliary atom `AUXi` for a negated literal only gets other literals if the negated one does not bind all its variables (`_binding_literals` in `negated_conditions.py`): the positive literals of the condition and body over these variables, and further ones only if they are needed to bind them. If this selection fails, `_bind_stepwise` looks for an order in which the literals can be evaluated, and uses `r(_,X)` for `r(N*N,X)` if `N` is not available. If this copies several literals of the body, they move to a rule for one auxiliary atom, which replaces them in the statement as well (`_join`): with at least three atoms, or with two if a variable that they share is not needed elsewhere. In measurements, it was slower for two atoms otherwise. Atoms that would only add unrelated variables to the relation, like `e(X,Y)` and `g(X,Z)` in `a(X,Y,Z) :- d(X), e(X,Y), g(X,Z), r(Y,Z), not p(X..1).`, are copied instead (`_independent_atom`), since the relation could be much larger than the rule needs. Literals with intensional functions, equations and atoms like `p(X*Y)` are always copied. Functions have become equations like `f(X)=FUN` before this step, so that they bind variables, too, but they are only copied if no other literal binds the variable.

Clingo rewrites the program again when it is added to the control. Its first rewriting replaces the `X` of `X = _` by a variable `__A_0` that is still marked as anonymous, so that the second one would treat its occurrences as different variables. `name_anonymous_variables` (`anonymous_variables.py`) removes the marks of variables that occur several times; the others keep them, since clingo projects them out.

Shared state lives in `RewriteContext` (`_rewritings/context.py`): the `funasp.core.Library`, the function-name prefix, the clingo `RewriteContext`, the accumulated sets of `SymbolSignature`s (`types.py`) of functions and auxiliary predicates, the names of constants and program parameters, and the theories. `EarlierPrograms` (also there) is what `Control` keeps between parse calls: the functions, their dependents, the integer functions and the theories.

- `funasp/core.py` — `Library` (a wrapper around clingo's `Library` that captures/normalizes log messages — e.g. "undefined predicate F…" → "undefined intensional function …" — and carries the `processing_statement` text used in error reports).
- `funasp/ast/` — the `ast` package. `__init__.py` re-exports the public API; `_core.py` holds the `Statement` wrapper, the `transform_iterable` AST-iteration helper, the parser-prefix constants (`PARSER_PREFIX`, `SOME_MARKER`, `PARSER_SOME_PREFIX`), and `_ast_to_str` (re-prints an as-parsed F-encoded statement back in FASP syntax for error/info messages); `_parsing.py` holds the parse wrappers (`parse_string`/`parse_files`); `_rewritings/` holds the rewrite pipeline.
- `funasp/util/ast.py` — AST helpers (`create_literal`, `is_function`, `FreshVariableGenerator`, `ParsingException`, `SyntacticError`, `RewritingException`, `SemanticError`).
- `funasp/solve.py` / `funasp/symbol.py` — `Model` wrapper that gives `Ff(t,v)` atoms and shown `__csp(f(t),v)` terms as `f(t)=v`, and symbol helpers.

### Printing assignments

The application prints models with clingo's own text output. `show_assignments.py` (enabled with `RewriteContext(show_assignments=True)`, which `FaspApp` sets except in Rewrite mode) hides the atoms of every function (and of the auxiliary predicates `AUXi`, `MDF_f` and `SDF_f`) with `#show Ff/n+1. [false]` and shows `#show __csp(f(X…),V) : Ff(X…,V).` in the program parts that assign it; `#show f\n.` selects functions. `FaspApp` sets clingo's option `--out-assign` to `__csp/2`, as clingcon does, so these terms are printed as `f(t)=v` below `Assignment:`.

### Constraints with clingcon

`funasp/theory.py` connects the optional Python package `clingcon` (built for clingo 6). `Control` registers it when a program has theory atoms of clingcon that the program does not define itself with `#theory`; `FaspApp` creates the theory object first to add its command-line options. `integer_functions.py` handles declarations `&int { f\1 }.` (removed from the program), which make `f\1` an intensional function even if no rule assigns it: `check_constraints` rejects functions in constraints that are assigned but not declared, except in arguments and conditions, and `restrict_integer_functions` turns the assigned value `Y` into `Y+0`, so that clingo ignores values that are not integers. The `#count` of a `#some` assignment counts `Y+0`, too, so that the function is undefined if no value is an integer. `theory_atoms.py` unnests functions in all theory atoms, whose terms are not clingo terms: in elements with a condition (and in directives like `&minimize`) the equation goes to the condition, otherwise to the body, also for functions in the arguments of the atom like `&p(f) { a }` (rejected in directives, which have no body). In constraints of clingcon, it does the same for the outermost arithmetic expressions in arguments (`x(X+1)` → `x(NUM)` with `NUM = X+1`), since clingcon reports an error if they are undefined. Functions with intervals in negated atoms, like `not &sum{ x } <= f(1..2)`, are replaced earlier, by `negated_conditions.py`. `rewrite_theory_atoms` then lets clingcon rewrite the statement, except for atoms like `&sum` if the program defines them itself. This has to happen before clingo's `ast.rewrite_statement`, which replaces the anonymous variables that clingcon counts. Clingcon adds `__csp(x,v)` to models, which is printed like shown functions.

`tests/test_clingcon.py` is skipped without clingcon, and then the coverage check fails. Install it with `pip install --no-deps --index-url https://test.pypi.org/simple/ clingcon==5.3.0.post18`. Never install it with its dependencies: the library of `clingo` replaces the one of `clingo-funasp`.

### The function prefix

Rewritten function predicates carry a prefix (default **`F`**, set via `--prefix-fun`). The parser hardcodes `F`/`FS`; `prefixes.py` renames to the configured prefix in the third pass. The `Model` wrapper strips the prefix so output shows function syntax rather than the internal predicates.

## Conventions

- Each rewriting concern is its own module under `funasp/ast/_rewritings/`; wire new steps into the pipeline in `_rewritings/__init__.py`, not inline.
- Transformers follow the clingo AST visitor contract: `singledispatchmethod` + `node.transform(lib, fn, …)` returning `None` for "unchanged" and a new node otherwise; rebuild via `node.update(lib, **changes)`.
- Integration tests (`tests/test_app.py`, `test_app_patch.py`, `test_control.py`) are slow and excluded from the fast sessions; pipeline unit tests live under `tests/rewriting/`, parser tests in `tests/test_parser.py`.
- `tests/rewriting/test_random_programs.py` compares the answer sets of random programs with those of an independent translation into plain ASP (`tests/random_programs.py`). After changing the pipeline, run it with more programs: `FUNASP_RANDOM_PROGRAMS=10000 python -m unittest tests.rewriting.test_random_programs`.
- `tests/rewriting/test_integration.py` asserts exact rewritten-program strings; when adding pipeline behavior, capture the actual output with a probe script first, sanity-check it, then hardcode it.
- Code style is enforced by `nox -s format` (autoflake + isort black-profile + black).

## Examples

`examples/*.lp` are funasp encodings (graph coloring, sudoku, hamiltonian, king, blocks, coins, …); `examples/pure_asp/` holds plain-ASP counterparts. `examples/constraints/` holds the encodings that need clingcon (expected solutions in `tests/test_clingcon.py`). They double as manual smoke tests: `funasp examples/<name>.lp` — and `tests/examples.py` pins their expected models.
