import Rule30.PentaTollEastStrikeGridPath

namespace Rule30.Penta.Toll.East.StrikeGrid
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 650
open HiddenTile.Holly.Home (batchSame loadSame)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open StrikePort (Digit Register)

/-! The last flight is 243 units deeper than a standard
Holly Nine return. Two entry commands and twenty-one skew pairs
bring its packet back to the fixed coordinates. -/

def skewed : Nat → Row → Row
  | 0,y => y
  | n+1,y => skew (skew (skew (skewed n y)))
def finish (y : Row) := Holly.Home.Nine.issue false 1274
  (Holly.load (spins 5) (Toll.entry (skewed 7 y)))

variable {x y : Row} {n : Nat} {a : StrikePort.Register}

theorem restored (h : Two.Feedback.Five.Held x (skewed n y) a) :
    Two.Feedback.Five.Held (drift x (78*n) (-33*↑n)) y a := by
  induction n generalizing x with
  | zero =>
    rw [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,origin,run]
    exact h
  | succ n ih =>
    have q := ih (triple (y:=skewed n y) h)
    rw [more,show 78+78*n=78*(n+1) by omega,
      show (-33:Int)+ -33*↑n= -33*↑(n+1:Nat) by omega] at q
    exact q

end Rule30.Penta.Toll.East.StrikeGrid
