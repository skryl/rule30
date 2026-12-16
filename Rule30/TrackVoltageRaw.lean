import Rule30.TrackVoltageTwice

namespace Rule30.TrackSignal.Beacon
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)

/-! A raw cell instead of the calibrated comparison.
Wait 2^j strobes. This is at most the time to the next launch. -/

open Span (clock train stride ray rank edge picture)

variable (P : Word)

theorem west (j : Nat) : (clock P).tap j<0 := by
  apply Int.lt_of_not_ge
  intro l
  apply ((clock P).change j).1
  change frame (train P).seed (stride P*2^j) _=(train P).seed _
  induction (2^j) with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Ruler.add]
    exact (Ruler.same (train P).ready _ _ l).trans ih

def sense (j : Nat) (x : Row) := frame x (stride P*2^j) (ray P j)

theorem voltage (j : Nat) (v : Word) :
    sense P j ((clock P).row (age j v))=v.headD true := by
  have e : age j v+2^j=0+2^(j+1)*(body v+3) := by
    rw [age,Nat.pow_succ,Nat.mul_assoc,show 2*(body v+3)=2*body v+5+1 by omega,
      Nat.mul_succ (2^j) (2*body v+5),Nat.zero_add]
  have l : (clock P).x ((clock P).tap (j+1))=false := (train P).start.2 _ (west P _)
  rw [sense,Span.ray,show stride P=(clock P).P from rfl,←Clock.add,e,Clock.stride,
    Clock.zero,l,Bool.false_xor]
  cases v with
  | nil => rfl
  | cons b v => cases b <;> simp [Queue.Binary.body] <;> omega

theorem direct (j : Nat) (v : Word) :
    Span.sample P j ((clock P).row (age j v))=sense P j ((clock P).row (age j v)) := by
  rw [Span.query,voltage]

theorem early (j : Nat) (b : Bool) (w : Word) :
    2^j≤Queue.Binary.cost (table P) j b w := by
  rw [Queue.Binary.cost,Queue.Binary.pop]
  cases b <;> simp <;> omega

end Rule30.TrackSignal.Beacon
