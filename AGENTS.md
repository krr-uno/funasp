# funasp — Agent Instructions

**funasp** extends [clingo 6](https://potassco.org/clingo-preview/python-api/clingo.html) with intensional functions via assignment rules:
```prolog
f(t1) := t2 :- Body.          % deterministic assignment
{ f(t1) := t2 } :- Body.      % choice assignment
f(t1) := #sum{ X : p(X) } :- Body.  % aggregate assignment
color(X) := #some{r;g;b} :- country(X).
```

## Deliberate behaviour

Several behaviours look like bugs but were chosen on purpose, e.g., `not p(X+1)` holds if `X` is not a number, `s :- not p(X).` is safe, `f = 1.` as a head is only imposed if `f` is defined, and `--prefix-fun` accepts any prefix. **Read [docs/design-decisions.md](docs/design-decisions.md) before reporting a bug or changing the semantics.** The main reference for the language is the [paper](https://arxiv.org/abs/2612.08207); where it is silent, coherence with it and with clingo 6 decides.

## Environment

- **Python ≥ 3.13** and **clingo-funasp** (clingo 6 fork with the FASP parser, pinned in `envs/requirements.txt`) are required.
- Recommended setup (conda):
  ```bash
  conda create -n funasp python=3.14
  conda activate funasp
  pip install -r envs/requirements.txt
  pip install -e .
  ```
- Run the solver: `funasp examples/family.lp`
- The tests in `tests/test_clingcon.py` need clingcon, and without them the coverage check fails. Install it with `pip install --no-deps --index-url https://test.pypi.org/simple/ clingcon==5.3.0.post18`, never with its dependencies, which overwrite the library of `clingo-funasp`.

## Build & Test

All dev tasks run via **nox** (uses the current env, no new venv):

| Command | What it does |
|---|---|
| `nox -s test` | Unit tests + 100% coverage check (excludes slow integration tests) |
| `nox -s ftest` | Fast tests only (no integration tests) |
| `nox -s slow_test` | Full test suite including integration tests |
| `nox -s format` | Format with black + isort + autoflake |
| `nox -s typecheck` | mypy `--strict` on `funasp/` |
| `nox -s lint` | pylint on `funasp/` |

Run a single test file directly:
```bash
python -m unittest tests.rewriting.test_integration -v
```

**100% coverage is enforced** on `funasp/` (tests excluded). Every new code path needs a test.

## Architecture

The `clingo_funasp` parser desugars FASP syntax at parse time into plain clingo AST with a name-prefix encoding: `f(t) := v` becomes the atom `Ff(t,v)` (prefix + value as last argument), `f(X) := #agg{…}` becomes the head aggregate `Ff(X) = #agg{…}`, `#some` uses the `FS` prefix, `#show p\n.` becomes `#show Fp/(n+1).`. Body occurrences stay untouched. The rewriting pipeline turns this syntactic encoding into semantically correct ASP.

```
funasp/
  __main__.py         # `funasp` script: version checks, then app.main
  app.py              # CLI entry (FaspApp wraps clingo App interface)
  control.py          # FASP-aware Control: parse → rewrite → solve
  core.py             # Library: wraps clingo Library, captures/normalizes log messages
  solve.py            # Model wrapper: renders Ff(t,v) atoms as f(t)=v
  symbol.py           # Symbol helpers
  theory.py           # optional clingcon backend for constraints
  ast/
    __init__.py       # public API re-exports
    _core.py          # Statement (original + rewritten), parser-prefix constants, _ast_to_str
    _parsing.py       # parse_string/parse_files wrappers over clingo_funasp.ast.parse_*
    _rewritings/
      __init__.py     # Pipeline orchestrator: rewrite_statements()
      context.py      # RewriteContext (shared state across rewriting), EarlierPrograms (state between parse calls)
      program_parts.py  # sections and parts of the program, and the functions that each part assigns
      types.py        # SymbolSignature, Dependent
      prefixes.py     # --prefix-fun: rename parser's F/FS to the configured prefix
      collectors.py   # intensional-function signatures from prefixed heads + collect_variables
      pools.py        # expand pools before the other steps, except in negated literals
      some_assignments.py  # FS aggregate → choice =1 + #count>=1 body; arguments like X+1 → ARG = X+1 in the body
      aggregates.py   # Ff(X) = #agg{…} head → Ff(X,W) head + body aggregate
      negated_literals.py  # not l → #false : l
      program_parameters.py  # rename #program parameters that have the name of a function
      integer_functions.py  # declarations &int { f\n }., checks and values of integer functions
      negated_conditions.py  # not p(f(X)) in conditions → not AUXi(X) + rule AUXi(X) :- p(f(X))
                             # not p(1..X) → not AUXi(X), true if a value is not in p or there is none
                             # not p(1;X) → not AUXi(X) + rule AUXi(X) :- p(1), p(X)
      unnesting.py    # statement-level driver: nested intensional f(t) → FUN var + comparison
      literals.py     # term-level unnesting logic
      shared_variables.py  # p(f(X)), q(f(X)) → one FUN var for equal terms
      comparisons.py  # intensional f(t)=v → Ff(t,v)
      theory_atoms.py  # functions in theory atoms, clingcon's own rewriting
      simplified_negation.py  # #false : p(X) → not p(X) where this has the same meaning
      anonymous_variables.py  # keeps clingo's second rewriting from splitting variables
      assigned_terms.py  # MDF_f(X) :- Body. for each rule assigning f(X)
      show_assignments.py  # show functions as terms __csp(f(X),V) for --out-assign
      guarantees.py   # which functions are surely defined, SDF_f(X) :- Body. and :- SDF_f(X), not Ff(X,_).
      constraints.py  # uniqueness constraints :- MDF_f(X), 1 < #count{V: Ff(X,V)}.
  util/
    ast.py            # AST helpers, FreshVariableGenerator, ParsingException, SyntacticError
    iterables.py      # iteration helpers
```

## Key Conventions

- **Rewriting pipeline** is driven by `rewrite_statements(ctx, statements)` in `ast/_rewritings/__init__.py`. Each step is a separate module; wire new steps there, not inline.
- **Parsing** goes through `funasp.ast.parse_string`/`parse_files` (wrappers over `clingo_funasp.ast.parse_*` that return `list[funasp.ast.Statement]` and raise `ParsingException`).
- Transformers use `singledispatchmethod` + `node.transform(lib, fn, …)`; return `None` for "unchanged", a new node otherwise; rebuild with `node.update(lib, **changes)`.
- **Integration tests** (`test_app.py`, `test_app_patch.py`, `test_control.py`) are slow and separated; fast unit tests live under `tests/rewriting/`; parser tests in `tests/test_parser.py`. `tests/rewriting/test_random_programs.py` compares random programs with an independent translation into plain ASP; after changing the pipeline, run it with `FUNASP_RANDOM_PROGRAMS=10000`.
- Code style: **black + isort + autoflake** (run `nox -s format`).

## Key Files for Understanding Patterns

- [funasp/ast/_rewritings/__init__.py](funasp/ast/_rewritings/__init__.py) — rewriting pipeline entry point
- [funasp/ast/_rewritings/comparisons.py](funasp/ast/_rewritings/comparisons.py) — the F-prefix encoding of functional equalities
- [funasp/control.py](funasp/control.py) — how parse + rewrite + solve fit together
- [tests/rewriting/test_integration.py](tests/rewriting/test_integration.py) — example rewriting tests (exact-string expectations)
- [tests/test_parser.py](tests/test_parser.py) — documents the parser's FASP encoding
- [examples/family.lp](examples/family.lp) — simple FASP example
