"""Copy the five-rule counter recipe and command offsets into the browser demo."""
from argparse import ArgumentParser
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))

from research.bobbin.shunt.bobbin_shunt import HIGH, HIGH_WRITER, LOW
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PLATE, PHASES


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    module = root / "docs" / "five-feedback.mjs"
    before, body = module.read_text().split("// BEGIN register recipe\n")
    current, after = body.split("// END register recipe")
    lines = [json.dumps(PLATE[j:j+77]) for j in range(0, len(PLATE), 77)]
    recipe = 'const plate=\n  ' + '+\n  '.join(lines) + ';\n'
    for name, value in [("phases", PHASES), ("low", LOW), ("high", HIGH),
                        ("writer", HIGH_WRITER)]:
        recipe += f'const {name}={json.dumps(value, separators=(",", ":"))};\n'
    if args.check:
        if current != recipe:
            raise SystemExit("The five-rule demo differs from the Python register recipe.")
    else:
        module.write_text(before+"// BEGIN register recipe\n"+recipe+"// END register recipe"+after)


if __name__ == "__main__":
    main()
