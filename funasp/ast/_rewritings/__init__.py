"""
Orchestration of the rewriting pipeline over the prefixed representation.

The ``clingo_funasp`` parser desugars FASP assignments at parse time into
plain clingo AST with prefixed atoms (``a := 1`` becomes ``Fa(1)``). This
pipeline turns that purely syntactic encoding into a semantically correct
ASP program, mirroring the old FASP-node pipeline:

1. Per statement: move negated atoms from the head to the body, expand pools, rewrite ``#some`` assignments, normalize aggregate
   assignments, rewrite negated body literals, and collect intensional function
   signatures, the names of constants, and the declarations of integer functions.
   Then rename program parameters that have the name of a function, and describe the
   program parts and the functions that they assign (``ProgramParts``).
2. Per statement: move arguments of ``#some`` assignments that may be undefined to the
   body, check that constraints only have integer functions, ignore assignments
   of other values to integer functions, lift negated condition literals over intensional
   functions into auxiliary rules, and add rules deriving the function terms that may be
   assigned. Then determine which functions are surely defined.
3. Per statement: unnest intensional functions, rename parser prefixes to the configured
   prefix, rewrite functional equalities into prefixed literals, let the theory solver
   rewrite its theory atoms, turn conditional literals back into negated ones where this
   has the same meaning, and run clingo's statement rewriting. Constants and the
   parameters of the current program part are protected from clingo's simplifications.
4. Append the uniqueness constraints to the program parts that assign the functions.
   Add constraints telling clasp which functions are surely defined where the program
   tests it. If requested by the context, show assignments as terms that clingo prints as such.
"""

from functools import partial
from typing import Iterable, Mapping, Sequence

from clingo_funasp import ast
from clingo_funasp.symbol import SymbolType

from funasp.ast import Statement

from .aggregates import rewrite_assignment_aggregates
from .anonymous_variables import name_anonymous_variables
from .assigned_terms import derive_assigned_terms
from .collectors import (
    collect_intensional_function_signatures,
    has_conditional_head,
)
from .comparisons import prefix_comparisons
from .constraints import PartStatements, part_statements
from .context import RewriteContext
from .guarantees import (
    AssignmentRecord,
    Definedness,
    analyze_definedness,
    definedness_rules,
)
from .integer_functions import (
    check_constraints,
    declare_integer_functions,
    restrict_integer_functions,
)
from .negated_conditions import lift_negated_conditions
from .negated_heads import move_negated_heads
from .negated_literals import rewrite_negated_body_literals
from .pools import expand_pools
from .prefixes import rename_prefixes
from .program_parameters import rename_program_parameters
from .program_parts import Part, ProgramParts
from .show_assignments import select_shown_functions
from .simplified_negation import simplify_negated_literals
from .some_assignments import (
    bind_some_arguments,
    is_some_assignment,
    rewrite_some_assignments,
)
from .theory_atoms import rewrite_theory_atoms
from .types import SymbolSignature
from .unnesting import unnest_statement


def clingo_rewrite_wrapper(
    context: RewriteContext, original: Statement, statement: ast.statements.Statement
) -> list[ast.statements.Statement]:
    """
    Wrapper for clingo's statement rewriting to handle errors.
    """
    try:
        context.lib.processing_statement(str(original))
        return [
            name_anonymous_variables(context.lib.library, new)
            for new in ast.rewrite_statement(context.ctx, statement)
        ]
    except RuntimeError as e:
        raise RuntimeError("rewriting failed", [(statement, e)])
    finally:
        context.lib.clear_processing_statement()


def _is_plain_fact(statement: ast.statements.Statement) -> bool:
    """
    Return whether a statement is a fact that no step of the pipeline changes.

    These are facts like ``edge(1,2).`` Large instances consist of them. Other names in
    the arguments could be functions or constants.
    """
    if not isinstance(statement, ast.statements.StatementRule) or statement.body:
        return False
    head = statement.head
    if not isinstance(head, ast.head.HeadSimpleLiteral):
        return False
    literal = head.literal
    return (
        isinstance(literal, ast.literals.LiteralSymbolic)
        and literal.sign == ast.literals.Sign.NoSign
        and isinstance(literal.atom, ast.terms.TermSymbolic)
        and all(
            argument.type in (SymbolType.Number, SymbolType.String)
            for argument in literal.atom.symbol.arguments
        )
    )


def _collect_functions(
    context: RewriteContext, statements: Sequence[Statement]
) -> ProgramParts:
    """
    Make assignments plain and collect what the other passes need to know.

    Returns the parts of the program with the functions that they assign.
    """
    assigned: list[set[SymbolSignature]] = []
    for stmt in statements:
        stmt.rewrite(partial(move_negated_heads, context))
        stmt.rewrite(partial(expand_pools, context))
        stmt.rewrite(partial(rewrite_some_assignments, context))
        stmt.rewrite(partial(rewrite_assignment_aggregates, context))
        stmt.rewrite(partial(rewrite_negated_body_literals, context))
        functions: set[SymbolSignature] = set()
        for clingo_stmt in stmt.rewritten:
            functions |= collect_intensional_function_signatures(clingo_stmt)
            context.has_conditional_heads |= has_conditional_head(clingo_stmt)
        assigned.append(functions)
        context.intensional_functions |= functions
        context.constrained_functions |= functions
        if isinstance(stmt.original, ast.statements.StatementConst):
            context.constants.add(stmt.original.name)
        if isinstance(stmt.original, ast.statements.StatementTheory):
            context.add_theory(stmt.original)
    for stmt in statements:
        stmt.rewrite(partial(declare_integer_functions, context))
    rename_program_parameters(context, statements)
    return ProgramParts(context, zip(statements, assigned))


def _add_auxiliary_rules(
    context: RewriteContext, program: ProgramParts
) -> dict[Part, Definedness]:
    """
    Add the rules for auxiliary atoms to the statements.

    Returns what is known about the functions that each part assigns.
    """
    records = {part: AssignmentRecord() for part in program.parts.values()}
    for section in program.enter_sections(context):
        part = section.part
        derive = partial(derive_assigned_terms, context, program, part, records[part])
        for stmt in section.statements:
            is_some = is_some_assignment(stmt.original)
            if is_some:
                stmt.rewrite(partial(bind_some_arguments, context))
            stmt.rewrite(partial(check_constraints, context))
            stmt.rewrite(partial(restrict_integer_functions, context, is_some=is_some))
            stmt.rewrite(partial(lift_negated_conditions, context))
            stmt.rewrite(derive)
    return {
        part: analyze_definedness(context, program, part, record)
        for part, record in records.items()
    }


def _flatten(context: RewriteContext, stmt: Statement) -> None:
    """Turn the functions in a statement into prefixed atoms."""
    stmt.rewrite(partial(unnest_statement, context))
    stmt.rewrite(partial(rename_prefixes, context))
    stmt.rewrite(partial(prefix_comparisons, context))
    stmt.rewrite(partial(rewrite_theory_atoms, context))
    stmt.rewrite(partial(simplify_negated_literals, context))
    stmt.rewrite(partial(clingo_rewrite_wrapper, context, stmt))


def _describe_definedness(
    context: RewriteContext, definedness: Mapping[Part, Definedness]
) -> dict[Part, list[PartStatements]]:
    """Return the flat statements telling clasp which functions are defined."""
    tested = frozenset(context.tested_functions)
    result: dict[Part, list[PartStatements]] = {}
    for part, known in definedness.items():
        context.projected_functions = known.projected
        result[part] = []
        for rule in definedness_rules(context, part, known, tested):
            stmt = Statement(context.lib.library, rule)
            _flatten(context, stmt)
            result[part].append((context.program_parameters, stmt.rewritten))
    context.set_program_parameters(())
    return result


def rewrite_statements(
    context: RewriteContext,
    statements: Iterable[Statement],
) -> list[Statement]:
    """
    Run the pipeline over parsed statements and return transformed statements.

    Each input :class:`~funasp.ast.Statement` keeps its ``original`` and has its
    ``rewritten`` list filled with the clingo statements it expands to. The
    uniqueness constraints are appended as additional wrapped statements.
    """
    new_statements = list(statements)
    program = _collect_functions(
        context, [stmt for stmt in new_statements if not _is_plain_fact(stmt.original)]
    )
    definedness = _add_auxiliary_rules(context, program)
    for section in program.enter_sections(context):
        context.projected_functions = definedness[section.part].projected
        for stmt in section.statements:
            _flatten(context, stmt)
    flat = _describe_definedness(context, definedness)
    shown = (
        select_shown_functions(context, new_statements)
        if context.show_assignments
        else ()
    )
    for constraint in part_statements(context, program, flat, shown):
        new_statements.append(Statement(context.lib.library, constraint))
    return new_statements
