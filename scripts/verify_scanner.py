#!/usr/bin/env python3
"""Generate and kernel-check a certificate for all 4096 scanner traces.

Run lake build Rule30.CompassPrefixes and then
lake env python3 scripts/verify_scanner.py from the repository root.
The complete check is intended for a separate long run, outside lake build.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from research.general.scanner_search.scanner_search import WIDTH, read_table

NAMESPACE = "Rule30.Rotor.Front.Pair.Compass.Port.Wake.Prefix"
FOLDER = ROOT / ".lake" / "ScannerProof"
SPLIT = 16
COUNT = 1 << WIDTH


def combine(names):
    """Use a balanced proof tree so that no long chain is elaborated."""
    if len(names) == 1:
        return names[0]
    mid = len(names)//2
    return f"(join {combine(names[:mid])} {combine(names[mid:])})"


def block(name, first, words):
    yield "import Rule30.CompassPrefixes"
    yield f"namespace {NAMESPACE}"
    yield "set_option Elab.async false"
    yield "set_option maxRecDepth 40000"
    yield "set_option maxHeartbeats 120000000"
    labels = []
    for j, w in enumerate(words, first):
        labels.append(f"word{j}")
        yield (f"private theorem word{j} : Covers {j} {j+1} :=\n"
               f"  singleton {j} {w} (by decide) (by decide +kernel)")
    yield (f"theorem {name} : Covers {first} {first+len(words)} :=\n"
           f"  {combine(labels)}")
    yield f"end {NAMESPACE}"


def conclusion(names):
    for name in names:
        yield f"import {name}"
    yield f"namespace {NAMESPACE}"
    yield f"theorem complete : Covers 0 {COUNT} :=\n  {combine(names)}"
    yield f"theorem twelve (t : Nat) (h : t < 4096) :\n" \
          "    ∃ w : Nat, w < 2^18 ∧ Programmed t w := all_programs complete t h"
    yield "#print axioms twelve"
    yield f"end {NAMESPACE}"


def check(name, lines):
    path = FOLDER / f"{name}.lean"
    artifact = path.with_suffix(".olean")
    path.write_text("\n".join(lines) + "\n")
    artifact.unlink(missing_ok=True)
    subprocess.run(["lean", "-j1", "-s", "49152", "-R", FOLDER, "-o", artifact, path],
                   env={**os.environ, "LEAN_PATH": str(FOLDER)+os.pathsep+os.environ["LEAN_PATH"]},
                   cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", action="store_true",
                        help="kernel-check four cases only, without the full theorem")
    args = parser.parse_args()
    words = read_table()
    if len(words) != COUNT or not all(type(w) is int and 0 <= w < 1 << 18 for w in words):
        raise ValueError("need exactly 4096 unsigned 18-bit witnesses")
    FOLDER.mkdir(parents=True, exist_ok=True)
    if args.sample:
        check("SampleRun", block("sampleRun", 0, words[:4]))
        print("Four certificates passed.")
        return
    names = []
    for i in range(0, COUNT, SPLIT):
        name = f"Group{i//SPLIT:03}"
        check(name, block(name, i, words[i:i+SPLIT]))
        names.append(name)
        print(f"{i+SPLIT}/{COUNT} certified", flush=True)
    check("ScannerComplete", conclusion(names))


if __name__ == "__main__":
    main()
