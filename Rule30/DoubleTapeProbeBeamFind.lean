import Rule30.DoubleTapeProbeBeamTrack

/-! The reader advances to a newly exposed tap only as needed.
Each failed comparison moves it one ray west. At the first
difference it keeps that ray and times a zero streak. The search
costs whole periods at the enlarged precision. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
open Sweep
set_option Elab.async false

def tested (k : Nat) (f : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | i+1 =>
    match tested k f i with
    | some j => some j
    | none => if trial f k i then some i else none

def seek (k : Nat) (f : Nat → Bool) := (tested k f (ticks k)).getD 0

theorem tested.first {k h : Nat} {f : Nat → Bool}
    (a : ∀ i<h, trial f k i=false) (b : trial f k h=true) (n : Nat) :
    tested k f n=if h<n then some h else none := by
  induction n with
  | zero => simp [tested]
  | succ n ih =>
    rw [tested,ih]
    by_cases e : h<n
    · rw [if_pos e,if_pos (show h<n+1 by omega)]
    rw [if_neg e]
    by_cases q : n=h
    · simp [q,b]
    rw [a n (by omega),if_neg (show ¬h<n+1 by omega)]
    rfl

theorem seek.first {k h : Nat} {f : Nat → Bool} (l : h<ticks k)
    (a : ∀ i<h, trial f k i=false) (b : trial f k h=true) : seek k f=h := by
  rw [seek,tested.first a b,if_pos l]
  rfl

theorem seek.correct {k d h : Nat} (t : Nat) (l : d+h=address k) :
    seek k (bitAt t k d h)=h := by
  have a : address k<ticks k := address.less _
  refine seek.first (by omega) (fun i p => ?_) ?_
  · rw [trial.result (by omega) (by omega),decide_eq_false (by omega)]
  rw [trial.result (by omega) (by omega),decide_eq_true l]

def settling (k h : Nat) := radix (k+1)*(h+1)

theorem settled (t k d h i : Nat) :
    bitAt t k d h (ticks k*(h+1)+i)=signal (t+settling k h) (d+h) i := by
  rw [bitAt,rayAt.stays _ (by rw [Nat.mul_succ];omega),ticks,Nat.mul_assoc]
  exact signal.later ..

theorem settling.modulus (t k h : Nat) : (t+settling k h)%16=t%16 := by
  have e : radix (k+1)=16*2^k := by
    rw [radix.double,radix]
    omega
  rw [settling,e,Nat.mul_assoc,Nat.add_mul_mod_self_left]

def scan (k r d : Nat) (f : Nat → Bool) : Nat × Nat :=
  let h := seek k f
  (h,listen k r (d+h) (fun i => f (ticks k*(h+1)+i)))

theorem scan.correct {t k d h r : Nat} (e : r%16=t%16) (l : d+h=address k) :
    scan k r d (bitAt t k d h)=(h,wait (start t) (k+1)) := by
  have m : r%16=(t+settling k h)%16 := by rw [settling.modulus,e]
  have y := (start.valid t).repeat (k+1) (h+1)
  rw [scan,seek.correct t l]
  simp only [settled,l,listen.correct m]
  rw [start,←advance.add] at y
  exact congrArg (Prod.mk h) y

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Beam
