import Rule30.CopperGuardHarborCheck

/-! Two autonomous starts differing at one cell, followed by
the complete four-case diagnostic on D and B at the fifth return.
Each check is reduced in the Lean kernel. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Trial


def program (d : Bool) := if d then 0x1041231c433ab7 else 0x1041231c433a97

def seed (d : Bool) := 0x24235fb173 ||| (program d <<< 38)
def start (d : Bool) := row (seed d)
def received := round (seed false) 256

def change (d b a c : Bool) :=
  (if d then 0 else 32) + 16*b.toNat + 2*a.toNat + c.toNat
def install (d b a c : Bool) := received ^^^ (change d b a c <<< 2598)
def branch (d b a c : Bool) := row (install d b a c)

def rounds (d b : Bool) :=
  (if d then (if b then 1395 else 1597) else (if b then 1381 else 1919)) - 256

theorem shortRun : Check (seed true) 15 false := by decide +kernel

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000

theorem longRun : Check (seed false) 1597 true := by decide +kernel

theorem routes : ∀d b : Bool,Check (install d b false false) (rounds d b) (d ^^ b) := by
  decide +kernel


end Trial

end Rule30.Copper.GuardHarbor
