"""Run an experiment by its original script name, from the repository root.

    python3 -m research rule30 0101 --ones 2 --steps 8
    python3 -m research experiments sweep
    python3 -m research complexity.switch --help

Pass --help after the name for the script's own help, where available.
See research/README.md for the topic index.
"""

from pathlib import Path
import runpy
import sys

from research import REPO_ROOT


def candidates(name):
    """Accept a bare stem or a study folder and stem. Never accept a path."""
    parts = name.removesuffix(".py").split(".")
    if len(parts) not in (1, 2) or not all(p.isidentifier() for p in parts):
        raise ValueError("Expected a script name, for example 'rule30' or 'spool.switch'.")
    folder = parts[0] if len(parts) == 2 else "*"
    return sorted(Path(__file__).parent.glob(f"*/{folder}/{parts[-1]}.py"))


def main():
    if len(sys.argv) == 1 or sys.argv[1] in {"-h", "--help"}:
        print(__doc__.strip())
        return
    script = sys.argv.pop(1)
    try:
        matches = candidates(script)
    except ValueError as error:
        sys.exit(str(error))
    if not matches:
        sys.exit(f"No script named {script}. See research/README.md.")
    if len(matches) != 1:
        choices = ", ".join(f"{p.parent.name}.{p.stem}" for p in matches)
        sys.exit(f"Multiple scripts named {script}. Choose one of {choices}.")
    name = ".".join(matches[0].relative_to(REPO_ROOT).with_suffix("").parts)
    runpy.run_module(name, run_name="__main__", alter_sys=True)


if __name__ == "__main__":
    main()
