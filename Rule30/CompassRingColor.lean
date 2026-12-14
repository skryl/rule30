import Rule30.CompassRingPeakFlow
import Rule30.CompassQueueFilter

/-!
A detector reads one colour per successive blank record. Its transition
may enter an absorbing alarm. There is no dependence on record depths,
times, or intervening rows after the record comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
open HeadPilot (q live)
open Pulse (Word)
open Queue.Filter (Machine)

variable {S : Type} (m : Machine S Nat)

def shift (v : Option S) (c : Nat) := v.bind (fun i => m.next i c)

inductive Flash (m : Machine S Nat) (x : Row) : Nat → Option S → Prop
  | stop {t} : Flash m x t none
  | step {t u v} : Link x t u → Flash m x u (shift m v (hue x t)) → Flash m x t v

def observed (x : Row) := Flash m x 0 (some m.start)

def trace (s : Nat) (v : Option S) : Nat → Option S
  | 0 => v
  | n+1 => trace (s+gap s) (shift m v (s%13)) n

def raises (s : Nat) (v : Option S) := ∃ n, trace m s v n=none

theorem tick (s : Nat) (v : Option S) :
    raises m s v ↔ raises m (s+gap s) (shift m v (s%13)) := by
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero =>
      rw [trace] at h
      rw [h]
      exact ⟨0,rfl⟩
    | succ n => exact ⟨n,h⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,h⟩

theorem flash_iff {s t : Nat} {v : Option S} (a : 0<s) (b : crest (live s) t) :
    Flash m (live s) t v ↔ raises m (s+t) v := by
  constructor
  · intro f
    induction f with
    | stop => exact ⟨0,rfl⟩
    | @step t u v g _ ih =>
      rw [tick]
      have h := ih g.last
      rw [(pair_iff a).mp g |>.2,←Nat.add_assoc,color] at h
      exact h
  rintro ⟨n,h⟩
  induction n generalizing t v with
  | zero =>
    rw [trace] at h
    rw [h]
    exact .stop
  | succ n ih =>
    have g := following a b
    refine .step g (ih g.last ?_)
    rw [←Nat.add_assoc,color]
    exact h

theorem encoded (w : Word) :
    observed m (code.row w) ↔ raises m (launch 0 w) (some m.start) := by
  rw [observed,Ring.encoded,row,flash_iff m (start w) (fun _ h => absurd h (Nat.not_lt_zero _))]
  rfl

theorem factorScale (j : Nat) {s : Nat} (p : 0<s) : gap (scale j*s)=scale j*gap s := by
  obtain ⟨k,h⟩ := factor p
  have e : level (scale j*s)=4*j+level s := by
    refine Gray.selected (m:=k) ?_
    rw [Nat.sub_add_cancel (Nat.mul_pos (positive j) p),Nat.pow_add,Nat.mul_assoc]
    exact congrArg (scale j*·) h
  rw [gap,e,Nat.pow_add]
  rfl

theorem rotate {j k : Nat} (e : j%3=k%3) (s : Nat) :
    scale j*s%13=scale k*s%13 := by
  rw [Nat.mul_mod,rotating,e,←rotating k,←Nat.mul_mod]

theorem repeated {j k : Nat} (e : j%3=k%3) {s : Nat} (a : 0<s) (v : Option S) (n : Nat) :
    trace m (scale j*s) v n=trace m (scale k*s) v n := by
  induction n generalizing v s with
  | zero => rfl
  | succ n ih =>
    rw [trace,trace,factorScale j a,factorScale k a,←Nat.mul_add,←Nat.mul_add,rotate e]
    exact ih (by omega) _

theorem cycle_iff {j k : Nat} (e : j%3=k%3) (w : Word) (v : Option S) :
    raises m (launch j w) v ↔ raises m (launch k w) v := by
  apply exists_congr
  intro n
  rw [launch,launch,repeated m e (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
