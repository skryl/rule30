import Rule30.CopperGuardHarborMoving

/-! Both actual inputs survive long enough for the fifth return.
The fifth C bit alone selects the two alternatives. These finite
checks are independent of any simulation outside Lean. -/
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
namespace Twin

open Rotor.Front.Pair.Compass.Four
open Counter (key)
open Trial (Mounted)


def program (b : Bool) := if b then 0x1041231c433ab4 else 0x1041231c433aa4
def seed (b : Bool) := 0x3e13341f35fb173 ||| (program b <<< 58)
def start (b : Bool) := row (seed b)
def stored (b : Bool) := round (seed b) 256
def payload (b c : Bool) := stored b ^^^ (if b=c then 0 else 2^2618)
def branch (b c : Bool) := row (payload b c)
def rounds (b c : Bool) := if b=c then 1656 else if c then 1720 else 1876

set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

theorem survived : ∀b : Bool,seed b%4=3 ∧ scan (seed b) 256≠0 := by decide +kernel

theorem destinations :
    ∀b c : Bool,Check (payload b c) (rounds b c-256) c := by decide +kernel


end Twin

end Rule30.Copper.GuardHarbor
