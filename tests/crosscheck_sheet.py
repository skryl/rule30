"""Compare every time-column bit on the 85 programmable six-label gates."""
from itertools import product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from double_live_grid import State
from two_column import wire
from two_column_sheet import TRANSFER, schedule
from two_column_regions import cascade, check as ranked, limit as budget, ranks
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


def check_ranks():
    source = r"""
import Rule30.TwoColumnRegionScale
open Rule30 Rule30.Two Rule30.Two.Column.Path.Region
def two (a b : Instr (Ray.Label 1)) : Ray.Table 1 := fun q => if q=0 then a else b
def bits (u : Bool) := if u then "1" else "0"
#eval IO.println (String.join ((Reach.Pool.catalog 1).flatMap fun a =>
  (Reach.Pool.catalog 1).flatMap fun b => [bits (check (two a b) Fin.val),
    bits (check (two a b) (fun i => 1-i.val))]))
#eval IO.println (bits (check Cascade.table Cascade.rank))
#eval IO.println (bits (check Cascade.table (fun _ => 0)))
#eval IO.println (limit Cascade.rank 0 2)
"""
    lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                          stdout=subprocess.PIPE, text=True)
    if lean.returncode:
        sys.exit(lean.stdout)
    digits = "".join(str(int(ranked(p, r))) for p in product(catalog(2), repeat=2)
                     for r in ((0, 1), (1, 0)))
    p = cascade(2)
    expected = [digits, str(int(ranked(p, ranks(p)))), str(int(ranked(p, (0,)*len(p)))),
                str(budget(p, 0, 2))]
    if lean.stdout.splitlines() != expected:
        raise AssertionError("region certificate disagreement")
    print("Lean and Python agree on 340 rank certificates and the cascade cutoff")


if __name__ == "__main__":
    check()
    check_ranks()
