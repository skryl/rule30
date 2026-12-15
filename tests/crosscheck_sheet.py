"""Compare every time-column bit on the 85 programmable six-label gates."""
from itertools import product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from double_live_grid import State
from two_column import wire
from two_column_sheet import TRANSFER, schedule
from two_reach_pool import catalog


def check():
    source = r"""
import Rule30.TwoColumnSheetCode
open Rule30 Rule30.Two Rule30.Two.Column.Path Rule30.Two.Column.Path.Six.Gate

def emitAll (f : Frames) : IO Unit := do
  for op in Reach.Pool.catalog 5 do
    for x in [0:2] do
      for y in [0:2] do
        let line := generate f (program op) x y
        IO.println (String.join (line.map fun b => if b then "1" else "0"))
#eval emitAll (layout 2)
"""
    lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                          stdout=subprocess.PIPE, text=True)
    if lean.returncode:
        sys.exit(lean.stdout)
    total = jobs = 0
    for (op, x, y), result in zip(product(catalog(6), range(2), range(2)),
                                  lean.stdout.splitlines(), strict=True):
        p = TRANSFER[:4]+(op, TRANSFER[5])
        trials, ends = schedule(p, State(0, x, y), 2, (4,))
        if result != wire(trials) or len(ends) != 27 or len(result) != 637:
            raise AssertionError((op, x, y, ends))
        total += len(result)
        jobs += 1
    if jobs != 340:
        raise AssertionError(jobs)
    print(f"Lean and Python agree on {total:,} ticks across {jobs} six-label schedules")


if __name__ == "__main__":
    check()
