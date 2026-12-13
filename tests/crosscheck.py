"""Compare the Lean and Python compilers on the same 63 finite tapes."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rule30 import latch_input, words

program = """
import Rule30
open Rule30

def tapes : List (List Bool) := [%s]
#eval IO.println (String.intercalate "\\n" (tapes.map fun w =>
    String.mk ((Latch.encoding.data w).map fun b => if b then '1' else '0')))
"""
inputs = list(words(5))
values = ["[" + ",".join("true" if c == "1" else "false" for c in w) + "]" for w in inputs]
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=program % ",".join(values),
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
for word, actual in zip(inputs, lean.stdout.splitlines(), strict=True):
    if actual != latch_input(word).data:
        raise AssertionError(f"compiler disagreement on {word!r}")
print(f"Lean and Python agree on {len(inputs)} latch inputs")
