import Rule30.CopperGuardRetryTrain

/-!
Calibrate one physical tap for a nominal date and a quiet input
shift. Advancing by the shift sufficiently many times complements
the tap. Some consecutive pair therefore differs. One half-period
then selects the orientation without depending on either execution.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open Queue.Fast (Clock)

def delta := 15*2^13
def limit (k : Nat) := 2^(k-12)
def raw (c : Clock) (k u : Nat) := c.row (u+2^k) (c.tap (k+1))
def trace (c : Clock) (k j : Nat) := raw c k (delta*j)
def change (c : Clock) (k j : Nat) := trace c k j ^^ trace c k (j+1)
def pick (c : Clock) (k : Nat) := Odometer.first (change c k) (limit k)
def phase (c : Clock) (k : Nat) :=
  let d := delta*pick c k
  if raw c k d then d else d+2^(k+1)

theorem gap : age 0 (input true)=age 0 (input false)+delta := rfl

variable (c : Clock) (k : Nat)

theorem opposite (u : Nat) : raw c k (u+2^(k+1))=(!raw c k u) := by
  rw [raw,Nat.add_right_comm,Bool.eq_not_of_ne (c.front _ _).1];rfl

theorem endTrace (h : 12≤k) : trace c k (limit k)≠trace c k 0 := by
  have g : delta*limit k=2^(k+1)*15 := by
    rw [delta,limit,Nat.mul_assoc,←Nat.pow_add,show 13+(k-12)=k+1 by omega,Nat.mul_comm]
  rw [trace,trace,g,Nat.mul_zero,raw,raw,Nat.zero_add,Nat.add_comm,c.stride]
  cases c.row (2^k) (c.tap (k+1)) <;> decide

theorem crossing (h : 12≤k) :
    raw c k (delta*pick c k)≠raw c k (delta*pick c k+delta) := by
  have f := Odometer.first_spec (change c k) (limit k)
  have e : trace c k (pick c k)≠trace c k (pick c k+1) := by
    intro z
    have a : change c k (pick c k)=false := by simp [change,z]
    have y : pick c k=limit k := f.2.2 a
    have g (j : Nat) (l : j≤pick c k) : trace c k j=trace c k 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have r : change c k j=false := f.2.1 j l
        rw [change] at r
        exact (show ∀ x y : Bool, (x ^^ y)=false → x=trace c k 0 → y=trace c k 0 by
          intro x y
          cases x <;> cases y <;> simp) _ _ r (ih (by omega))
    exact endTrace c k h (g _ (Nat.le_of_eq y.symm))
  rw [trace,trace,Nat.mul_succ] at e
  exact e

theorem pair (h : 12≤k) :
    raw c k (phase c k)=true ∧ raw c k (phase c k+delta)=false := by
  have g := crossing c k h
  rw [phase]
  split
  · rename_i e
    exact ⟨e,Bool.eq_false_iff.mpr (fun a => g (e.trans a.symm))⟩
  rename_i e
  rw [opposite,Nat.add_right_comm,opposite,Bool.eq_false_iff.mpr e,
    Bool.eq_not_of_ne (Ne.symm g),Bool.eq_false_iff.mpr e]
  decide

theorem calibrated (h : 12≤k) (b : Bool) (w : Word) :
    c.row (phase c k+age k (b::w)) (c.tap (k+1))=b := by
  rw [GuardMarch.phase,←Nat.add_assoc,c.stride,←raw,(pair c k h).1]
  cases b <;> simp [Bool.toNat] <;> omega

theorem standby (h : 12≤k) (w : Word) :
    c.row (phase c k+delta+age k (false::w)) (c.tap (k+1))=true := by
  rw [GuardMarch.phase,←Nat.add_assoc,c.stride,←raw,(pair c k h).2]
  simp [Bool.toNat]

end Rule30.Copper.GuardRetry
