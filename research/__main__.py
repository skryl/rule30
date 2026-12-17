"""Run an experiment by its original script name, from the repository root.

    python3 -m research rule30 0101 --ones 2 --steps 8
    python3 -m research experiments sweep

Pass --help after the name for the script's own help, where available.
See research/README.md for the topic index.
"""

from pathlib import Path
import runpy
import sys

from research import REPO_ROOT


def main():
    if len(sys.argv) == 1 or sys.argv[1] in {"-h", "--help"}:
        print(__doc__.strip())
        return
    stem = sys.argv.pop(1).removesuffix(".py")
    if not stem.isidentifier():
        sys.exit("Expected a script name, for example 'rule30'.")
    matches = list(Path(__file__).parent.glob(f"*/*/{stem}.py"))
    if not matches:
        sys.exit(f"No script named {stem}.py. See research/README.md.")
    if len(matches) != 1:
        sys.exit(f"Multiple scripts named {stem}.py. Use the full Python module name.")
    name = ".".join(matches[0].relative_to(REPO_ROOT).with_suffix("").parts)
    runpy.run_module(name, run_name="__main__", alter_sys=True)


if __name__ == "__main__":
    main()
