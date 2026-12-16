import Rule30.TrackWestGap

namespace Rule30.TrackSignal.West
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
open Span (clock stride picture)

/-! At every probe and at every echo, the eastern gap has
width at least the command rank plus one. -/

variable (P : Word)

def delay (j k : Nat) := 2^j+2^(j+2)*k
def row (j k : Nat) (x : Row) := frame x (stride P*delay j k)

theorem dist (j : Nat) : (clock P).tap j+↑j<0 := by
  induction j with
  | zero => simpa using Beacon.west P 0
  | succ j ih => have := (clock P).decrease j;omega

theorem actual (j k : Nat) (v : Word) :
    row P j k ((clock P).row (age j v)) =
      (clock P).row (age j v+2^j+2^(j+2)*k) := by
  rw [row,show stride P=(clock P).P from rfl,←Clock.add,delay,←Nat.add_assoc]

theorem value (j k : Nat) (v : Word) :
    row P j k ((clock P).row (age j v)) (Span.ray P j)=v.headD true := by
  have e := Beacon.voltage P j v
  rw [Beacon.sense,show stride P=(clock P).P from rfl,←Clock.add] at e
  have d := (clock P).decrease (j+1)
  rw [actual,Span.ray,Clock.periodic _ _ _ _ _ d]
  exact e

theorem clear (j k : Nat) (v : Word) :
    Gap (row P j k ((clock P).row (age j v))) (Span.ray P j) (j+1) := by
  have e : age j v+2^j+2^(j+2)*k=0+2^(j+1)*(body v+3+2*k) := by
    rw [Nat.pow_succ 2 (j+1),Nat.zero_add,Nat.mul_add (2^(j+1)) (body v+3),
      Nat.mul_assoc (2^(j+1)) 2 k,age,Nat.pow_succ,Nat.mul_assoc (2^j) 2 (body v+3),
      show 2*(body v+3)=2*body v+5+1 by omega,Nat.mul_succ (2^j) (2*body v+5)]
  intro z l r
  rw [actual,e,Clock.periodic _ _ _ _ z l,Clock.zero]
  have := dist P (j+1)
  unfold Span.ray at r
  exact (Span.train P).start.2 _ (by change z<(0:Int);omega)

end Rule30.TrackSignal.West
