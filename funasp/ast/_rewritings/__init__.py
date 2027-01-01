"""
Orchestration of the rewriting pipeline over the prefixed representation.

The ``clingo_funasp`` parser desugars FASP assignments at parse time into
plain clingo AST with prefixed atoms (``a := 1`` becomes ``Fa(1)``). This
pipeline turns that purely syntactic encoding into a semantically correct
ASP program, mirroring the old FASP-node pipeline:

1. Per statement: move doubly negated atoms from the head to the body, expand pools, rewrite ``#some`` assignments, normalize aggregate
   assignments, rewrite negated body literals, and collect intensional function
   signatures, the names of constants, and the declarations of integer functions.
   Then rename program parameters that have the name of a function.
2. Per statement: move arguments of ``#some`` assignments that may be undefined to the
   body, check that constraints only have integer functions, ignore assignments
   of other values to integer functions, lift negated condition literals over intensional
   functions into auxiliary rules, add rules deriving the function terms that may be
   assigned, unnest intensional functions, rename parser prefixes to the configured
   prefix, rewrite functional equalities into prefixed literals, let the theory solver
   rewrite its theory atoms, turn conditional literals back into negated ones where this
   has the same meaning, and run clingo's statement rewriting. Constants and the
   parameters of the current program part are protected from clingo's simplifications.
3. Append the uniqueness constraints to the program parts that assign the functions.
   Add constraints telling clasp which functions are surely defined where the program
   tests it. If requested by the context, show assignments as terms that clingo prints as such.
"""

from functools import partial
from typing import Iterable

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
from .constraints import ProgramParts
from .context import RewriteContext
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
from .show_assignments import select_shown_functions
from .simplified_negation import simplify_negated_literals
from .some_assignments import (
    bind_some_arguments,
    is_some_assignment,
    rewrite_some_assignments,
)
from .theory_atoms import rewrite_theory_atoms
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
    new_statements: list[Statement] = []
    rewritable: list[Statement] = []
    parts = ProgramParts(context)
    for stmt in statements:
        new_statements.append(stmt)
        if _is_plain_fact(stmt.original):
            continue
        rewritable.append(stmt)
        if isinstance(stmt.original, ast.statements.StatementProgram):
            parts.enter(stmt.original)
        stmt.rewrite(partial(move_negated_heads, context))
        stmt.rewrite(partial(expand_pools, context))
        stmt.rewrite(partial(rewrite_some_assignments, context))
        stmt.rewrite(partial(rewrite_assignment_aggregates, context))
        stmt.rewrite(partial(rewrite_negated_body_literals, context))
        for clingo_stmt in stmt.rewritten:
            functions = collect_intensional_function_signatures(clingo_stmt)
            context.intensional_functions |= functions
            parts.assign(functions)
            context.constrained_functions |= functions
            context.has_conditional_heads |= has_conditional_head(clingo_stmt)
        if isinstance(stmt.original, ast.statements.StatementConst):
            context.constants.add(stmt.original.name)
        if isinstance(stmt.original, ast.statements.StatementTheory):
            context.add_theory(stmt.original)
    for stmt in rewritable:
        stmt.rewrite(partial(declare_integer_functions, context))
    rename_program_parameters(context, rewritable)
    parts.forget_parameters()

    def finish(stmt: Statement) -> None:
        """Apply the steps that turn functions into prefixed atoms."""
        stmt.rewrite(partial(unnest_statement, context))
        stmt.rewrite(partial(rename_prefixes, context))
        stmt.rewrite(partial(prefix_comparisons, context))
        stmt.rewrite(partial(rewrite_theory_atoms, context))
        stmt.rewrite(partial(simplify_negated_literals, context))
        stmt.rewrite(partial(clingo_rewrite_wrapper, context, stmt))

    context.set_program_parameters(())
    parts.restart()
    for stmt in rewritable:
        for directive in stmt.rewritten:
            if isinstance(directive, ast.statements.StatementProgram):
                context.set_program_parameters(directive.arguments)
                parts.enter(directive)
        is_some = is_some_assignment(stmt.original)
        if is_some:
            stmt.rewrite(partial(bind_some_arguments, context))
        stmt.rewrite(partial(check_constraints, context))
        stmt.rewrite(partial(restrict_integer_functions, context, is_some=is_some))
        stmt.rewrite(partial(lift_negated_conditions, context))
        stmt.rewrite(partial(derive_assigned_terms, context, parts))
    parts.select_guarantees()
    context.set_program_parameters(())
    parts.restart()
    parts.enter_final()
    for stmt in rewritable:
        for directive in stmt.rewritten:
            if isinstance(directive, ast.statements.StatementProgram):
                context.set_program_parameters(directive.arguments)
                parts.enter(directive)
                parts.enter_final()
        finish(stmt)
    parts.add_guarantees(finish)

    shown = (
        select_shown_functions(context, new_statements)
        if context.show_assignments
        else ()
    )
    for constraint in parts.constraints(shown):
        new_statements.append(Statement(context.lib.library, constraint))
    return new_statements
