import Rule30.WatchHeadCanalChimeLead
import Rule30.WatchHeadCanalFit

/-! A uniform operation for putting
earlier commands in front of it. The operation consumes an ordinary
duration and is independent of the final command and its output. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Compass.Pulse (Word)

variable (t : Nat) (a : Bool)

def depth := t+13
def edge := site (depth t)
def endRow := lay (edge t) 0 (seed a)
def assembled := Latch.fit (fun _ => false) t (edge t+41) (endRow t a)
def wire := edge t+39-↑t
def width := 40*t+574

theorem order : wire t=↑(width t)-2 := by unfold wire edge site depth width;omega

theorem space (j : Int) (l : edge t+41<j) : endRow t a j=false := by
  have h : seed a<2^41 := by cases a <;> decide +kernel
  rw [endRow,lay,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem blank (u : Nat) (i : Int) : run (fun _ => false) u i=false := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih => rw [run,Rule30.step,ih,ih,ih];rfl

theorem arrival : run (assembled t a) t=endRow t a := by
  funext i
  rw [assembled,(Latch.fitted ..).1]
  by_cases h : i≤edge t+41
  · exact if_pos h
  exact (if_neg h).trans ((blank t i).trans (space _ _ _ (by omega)).symm)

theorem right (u : Nat) (l : u≤t) (i : Int) (p : wire t+2+↑u<i) :
    run (assembled t a) u i=false := by
  unfold assembled
  exact ((Latch.fitted _ _ _ _).2 u l i (by unfold wire at p;omega)).trans (blank _ _)

theorem rear : Lower (run (assembled t a) t) (Latch.origin t 0) 8 := by
  rw [arrival,endRow]
  have h := Fork.westward (lower (edge t) 0 (seed a)) 8
  rw [show edge t-41*↑(8:Nat)=Latch.origin t 0 by
    unfold edge depth Latch.origin Latch.distance site;omega] at h
  exact h

theorem west : Lower (assembled t a) 0 0 := Latch.initial (n:=0) (rear t a)
theorem before (u : Nat) (l : u≤t) : ¬Watched.alarm.fires (run (assembled t a) u) :=
  Latch.before (rear t a) _ l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
