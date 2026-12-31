import sys
from typing import Optional, Sequence

from clingo_funasp import core
from clingo_funasp.app import App, AppOptions, clingo_main
from clingo_funasp.control import Control as ClingoControl
from clingo_funasp.control import ControlMode as ClingoControlMode
from colorama import Fore, Style
from colorama import deinit as colorama_deinit
from colorama import init as colorama_init

from funasp.__version__ import __version__
from funasp.control import Control
from funasp.core import Library
from funasp.symbol import ASSIGNMENT_NAME
from funasp.theory import create_clingcon
from funasp.util.ast import ParsingException, RewritingException

#: The exit code if parsing or rewriting fails, as in clingo.
PARSING_OR_REWRITING_FAILED = 65


class FaspApp(App):
    def __init__(self, library: Library, clingo_options: Sequence[str]) -> None:
        """Initialize the FaspApp instance."""
        super().__init__("funasp", __version__, logger=library.clingo_logger)
        self._library = library
        self._clingo_options = clingo_options
        self._prefix = "F"
        self._control: Optional[Control] = None
        self._errors: list[Exception] = []
        self._clingcon = create_clingcon(library)

    def register_options(self, options: AppOptions) -> None:
        """Register the command-line options supported by this application."""
        options.add(
            "fasp",
            "prefix-fun",
            "Set prefix for rewritten function predicates (default: F).",
            self._set_prefix,
            argument="<prefix>",
        )
        if self._clingcon is not None:
            self._clingcon.register_options(options)
        options.set_default_value("out-assign", f"{ASSIGNMENT_NAME}/2")

    def validate_options(self) -> None:
        """Check the options of clingcon."""
        if self._clingcon is not None:
            self._clingcon.validate_options()

    def _set_prefix(self, prefix: str) -> None:
        """Store the prefix used for rewritten function predicates."""
        self._prefix = prefix

    def main(self, clingo_control: ClingoControl, files: Sequence[str]) -> None:
        """Parse the input files and either print the rewrite or run solving."""
        prefix = self._prefix
        self._control = Control(
            self._library,
            self._clingo_options,
            prefix,
            clingo_control,
            show_assignments=clingo_control.mode != ClingoControlMode.Rewrite,
            is_complete=True,
            clingcon=self._clingcon,
        )
        try:
            self._control.parse_files(files)
            if clingo_control.mode == ClingoControlMode.Rewrite:
                print(self._control.get_rewritten_program())
                return
        except (ParsingException, RewritingException) as e:
            # The logger has already printed the errors of the parser.
            if isinstance(e, RewritingException) or self._library.logger is None:
                for error in e.errors:
                    sys.stderr.write(str(error) + "\n")
            self._errors.append(e)
            return
        except RuntimeError as e:
            if e.args[:1] == ("rewriting failed",):
                self._errors.append(e)
                return
            raise e  # pragma: no cover
        self._control.main()

    @property
    def has_errors(self) -> bool:
        """Return whether parsing or rewriting failed."""
        return bool(self._errors)

    def report_error_summary(self) -> None:
        """Print a short summary for parsing or rewriting failures."""
        if any(isinstance(error, ParsingException) for error in self._errors):
            print(
                Style.BRIGHT
                + Fore.RED
                + "*** ERROR: (fasp):"
                + Style.RESET_ALL
                + " parsing failed\n",
                file=sys.stderr,
            )
        if any(
            isinstance(error, RewritingException)
            or (
                isinstance(error, RuntimeError)
                and error.args[:1] == ("rewriting failed",)
            )
            for error in self._errors
        ):
            print(
                Style.BRIGHT
                + Fore.RED
                + "*** ERROR: (fasp):"
                + Style.RESET_ALL
                + " rewriting failed\n",
                file=sys.stderr,
            )


def fasp_main(
    library: Library, options: list[str] | None = None, raise_errors: bool = False
) -> int:
    """
    Main function for the fasp application.

    Parameters
    ----------
    library
        The Clingo library to use.
    options
        Command line options to pass to the application.
    raise_errors
        If True, raise exceptions on errors instead of printing them.

    Returns
    -------
    int
        The exit code of clingo, or 65 if parsing or rewriting failed.
    """
    colorama_init(autoreset=True)
    if options is None:  # pragma: no cover
        options = []
    app = FaspApp(library, options)
    # options.append("--outf=3")
    try:
        result = clingo_main(library.library, options, app)
        app.report_error_summary()
        return PARSING_OR_REWRITING_FAILED if app.has_errors else result
    except Exception:  # pragma: no cover
        if raise_errors:
            raise
        return 1
    finally:
        colorama_deinit()


def main(options: Sequence[str] = ()) -> int:
    """Create the shared library wrapper and run the CLI application."""

    def logger(ty: core.MessageCode, message: str) -> None:
        """Forward clingo log messages to standard error."""
        sys.stderr.write(message + "\n")

    with Library(logger=logger) as library:
        return fasp_main(library, list(options))
    return 1  # pragma: no cover
