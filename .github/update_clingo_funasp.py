"""
Helpers for the "Update clingo-funasp" workflow (update-clingo-funasp.yml).

Subcommands:

- ``check``: print ``latest=<version>`` if PyPI has a clingo-funasp release
  newer than every build the requirement in envs/requirements.txt allows,
  and ``latest=`` otherwise. The output is meant for ``$GITHUB_OUTPUT``.
- ``bound VERSION``: require exactly that build in envs/requirements.txt and
  pyproject.toml (``>=VERSION,<next post release``).
- ``bump``: increment the patch version in funasp/__version__.py and
  pyproject.toml and print the new version.
"""

import argparse
import json
import re
import sys
import urllib.request
from pathlib import Path

from packaging.requirements import Requirement
from packaging.version import Version

PACKAGE = "clingo-funasp"
REQUIREMENTS = Path("envs/requirements.txt")
PYPROJECT = Path("pyproject.toml")
VERSION_FILE = Path("funasp/__version__.py")

REQUIREMENT_RE = re.compile(r"clingo-funasp[^\"\n]*")
PROJECT_VERSION_RE = re.compile(r'^version = "([0-9]+\.[0-9]+\.[0-9]+)"$', re.M)
MODULE_VERSION_RE = re.compile(r'^__version__ = "([0-9]+\.[0-9]+\.[0-9]+)"$', re.M)


def current_requirement() -> Requirement:
    """Return the clingo-funasp requirement in envs/requirements.txt."""
    match = REQUIREMENT_RE.search(REQUIREMENTS.read_text(encoding="utf-8"))
    if match is None:
        sys.exit(f"no {PACKAGE} requirement in {REQUIREMENTS}")
    return Requirement(match.group(0).strip())


def released_versions() -> list[Version]:
    """Return the clingo-funasp versions on PyPI that have files and are not yanked."""
    url = f"https://pypi.org/pypi/{PACKAGE}/json"
    with urllib.request.urlopen(url, timeout=60) as response:
        releases = json.load(response)["releases"]
    return [
        Version(version)
        for version, files in releases.items()
        if files and not all(file.get("yanked", False) for file in files)
    ]


def check() -> None:
    """Print the newest release if the current requirement excludes it."""
    requirement = current_requirement()
    versions = released_versions()
    allowed = [
        v for v in versions if requirement.specifier.contains(v, prereleases=True)
    ]
    latest = max(versions)
    newer = not allowed or latest > max(allowed)
    print(f"latest={latest if newer else ''}")
    print(f"Requirement: {requirement}; newest on PyPI: {latest}", file=sys.stderr)


def next_build(version: Version) -> str:
    """Return the post release after version."""
    return f"{version.base_version}.post{(version.post or 0) + 1}"


def bound(version_text: str) -> None:
    """Require exactly the given clingo-funasp build."""
    version = Version(version_text)
    new = f"{PACKAGE}>={version},<{next_build(version)}"
    for path in (REQUIREMENTS, PYPROJECT):
        text = path.read_text(encoding="utf-8")
        text, count = REQUIREMENT_RE.subn(new, text, count=1)
        if count != 1:
            sys.exit(f"no {PACKAGE} requirement in {path}")
        path.write_text(text, encoding="utf-8")
    print(new)


def bump() -> None:
    """Increment the patch version and print the new version."""
    module = VERSION_FILE.read_text(encoding="utf-8")
    match = MODULE_VERSION_RE.search(module)
    if match is None:
        sys.exit(f"no version in {VERSION_FILE}")
    major, minor, patch = (int(part) for part in match.group(1).split("."))
    new = f"{major}.{minor}.{patch + 1}"
    VERSION_FILE.write_text(
        MODULE_VERSION_RE.sub(f'__version__ = "{new}"', module), encoding="utf-8"
    )
    pyproject = PYPROJECT.read_text(encoding="utf-8")
    pyproject, count = PROJECT_VERSION_RE.subn(f'version = "{new}"', pyproject)
    if count != 1:
        sys.exit(f"no version in {PYPROJECT}")
    PYPROJECT.write_text(pyproject, encoding="utf-8")
    print(new)


def run() -> None:
    """Parse arguments and run the subcommand."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("check")
    bound_parser = commands.add_parser("bound")
    bound_parser.add_argument("version")
    commands.add_parser("bump")
    args = parser.parse_args()
    if args.command == "check":
        check()
    elif args.command == "bound":
        bound(args.version)
    else:
        bump()


if __name__ == "__main__":
    run()
