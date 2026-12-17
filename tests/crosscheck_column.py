"""Optional slower comparison of complete two- and three-label inputs."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from research.double.live_grid.double_live_grid import Instruction, State as GridState
from research.two.column_machine import two_column_machine as column_machine

# Cross the actual finite space encoder, including the alternating seam.
twin_program = r"""
import Rule30.TwoColumnTwinWires
open Rule30 Rule30.Two Rule30.Two.Column.Path
def lines (x : Nat) :=
  let p : Ray.Table 1 := fun q => if q=0 then .decX 0 1 else .halt
  let bits := Stream.encode.data (Twin.program p ⟨0,x,0⟩)
  String.join (bits.map fun b => if b then "1" else "0")
#eval IO.println (String.intercalate "\n" ([0,1].map lines))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=twin_program,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
pair = (Instruction("decX", 0, 1), Instruction("halt"))
patches = [column_machine.complete_pair(pair, GridState(0, x, 0)).data for x in (0, 1)]
if lean.stdout.splitlines() != patches:
    raise AssertionError("stationary two-label full input disagreement")
print("Lean and Python agree on all 1,250 sites in two complete two-label inputs")

# The pruned three-label frontier must produce the same candidate order.
route_source = r"""
import Rule30.TwoColumnRouteDate
open Rule30 Rule30.Two Rule30.Two.Column.Path
def drain : Ray.Table 2 := fun q =>
  if q=0 then .decX 0 1 else if q=1 then .decY 0 2 else .halt
#eval IO.println (String.join ((Triple.program drain ⟨0,1,1⟩).map fun b =>
  if b then "1" else "0"))
"""
lean = subprocess.run(["lake", "env", "lean", "--stdin"], input=route_source,
                      stdout=subprocess.PIPE, text=True)
if lean.returncode:
    sys.exit(lean.stdout)
drain = (Instruction("decX", 0, 1), Instruction("decY", 0, 2), Instruction("halt"))
u, _ = column_machine.triple_schedule(drain, GridState(0, 1, 1))
if lean.stdout.splitlines() != [column_machine.wire(u)]:
    raise AssertionError("three-label input disagreement")
print("Lean and Python agree on all 2,171 ticks of the three-label countdown")
