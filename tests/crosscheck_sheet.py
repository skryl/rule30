"""Compare every time-column bit on the 85 programmable six-label gates."""
from itertools import product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from research.double.live_grid.double_live_grid import Instruction, State
from research.two.column.two_column import wire
from research.two.column_sheet.two_column_sheet import TRANSFER, schedule
from research.two.column_regions.two_column_regions import canonical, cascade, check as ranked, limit as budget, ranks
from research.two_reach.pool.two_reach_pool import catalog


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
import Rule30.TwoColumnRegionScan
import Rule30.TwoColumnRegionCache
open Rule30 Rule30.Two Rule30.Two.Column.Path Rule30.Two.Column.Path.Region
def two (a b : Instr (Ray.Label 1)) : Ray.Table 1 := fun q => if q=0 then a else b
def bits (u : Bool) := if u then "1" else "0"
#eval IO.println (String.join ((Reach.Pool.catalog 1).flatMap fun a =>
  (Reach.Pool.catalog 1).flatMap fun b => [bits (check (two a b) Fin.val),
    bits (check (two a b) (fun i => 1-i.val))]))
#eval IO.println (bits (check Cascade.table Cascade.rank))
#eval IO.println (bits (check Cascade.table (fun _ => 0)))
#eval IO.println (Region.limit Cascade.rank 0 2)
def verdict (p : Ray.Table m) := do
  IO.println ((Paths.labels m).map (Graph.fast p))
  IO.println (bits (Graph.recognize p))

def tricky (closed : Bool) : Ray.Table 7 := fun q =>
  match q.val with
  | 0 => .incX 6
  | 1 => .decY 0 4
  | 2 => .incY 3
  | 3 => .decX 2 1
  | 4 => .decX 3 5
  | 5 => if closed then .incY 5 else .halt
  | 6 => .incX 1
  | _ => .halt
#eval verdict Cascade.table
#eval verdict (tricky false)
#eval verdict (tricky true)
#eval do
  let u := Sheet.scan Cascade.table 0 2 123
  IO.println u.2.length
  for x in [0:2] do
    for y in [0:2] do
      IO.println (String.join ((Sheet.generate Cascade.table ⟨0,x,y⟩ u.1).map bits))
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
    tricky = (Instruction("incX", 6),)+TRANSFER[1:]+(
        Instruction("incX", 1), Instruction("halt"))
    closed = tricky[:5]+(Instruction("incY", 5),)+tricky[6:]
    for table in (p, tricky, closed):
        expected.extend([str(list(canonical(table))), str(int(ranked(table, ranks(table))))])
    expected.append("0")
    for x, y in product(range(2), repeat=2):
        trials, ends = schedule(p, State(0, x, y), 2)
        if len(ends) != 123 or ends[-1] != 1651:
            raise AssertionError((x, y, ends))
        expected.append(wire(trials))
    if lean.stdout.splitlines() != expected:
        raise AssertionError("region certificate disagreement")
    print("Lean and Python agree on 340 certificates, 3 automatic rankings and 6,604 cascade ticks")


if __name__ == "__main__":
    check()
    check_ranks()
