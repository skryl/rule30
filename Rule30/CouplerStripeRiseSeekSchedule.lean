import Rule30.CouplerStripeRiseRelayResult

/-! The only phase information needed is a single physical
cell at time zero. A fixed timetable then runs the comparison
at 41 and 60 beats on successive doubled scales. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def phase (x : Row) := (!x 0).toNat

def start (m : Nat) := 2^m*41-1

def finish (m : Nat) := skip m (start m)

variable {m e : Nat} {x : Row} {i : Int} {u z : Bool}

theorem align (p : Pins x i e u z) (h : Setup m i e) : phase x=e := by
  have d := h.rank.depth
  have f := h.phase
  rw [phase,p.head 0 (by omega)]
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · rw [Switch.Register.start]
    decide
  rw [show 1=0+1 by rfl,Switch.Register.advance,Switch.Register.start]
  decide

theorem pos (m : Nat) : 0<start m ∧ start m<finish m := by
  have : 0<2^m := Nat.pow_pos (by decide)
  unfold finish Pair.Script.skip start
  omega

theorem next (m : Nat) : start (m+1)=jump m (start m) false := by
  have : 0<2^m := Nat.pow_pos (by decide)
  simp only [start,Pair.Script.jump,Nat.pow_succ,Bool.false_eq_true,if_false]
  omega

theorem dates (m : Nat) :
    1+start m=unit m 20 ∧ 1+finish m=unit (m+2) 7 := by
  have : 0<2^m := Nat.pow_pos (by decide)
  simp only [finish,Pair.Script.skip,start,unit,Nat.pow_add]
  omega

theorem clocks (m : Nat) : start m=clock m true 20-1 ∧ finish m=clock m false 29-1 := by
  have : 0<2^m := Nat.pow_pos (by decide)
  simp only [finish,Pair.Script.skip,start,clock,Bool.false_eq_true,if_false,if_true]
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
