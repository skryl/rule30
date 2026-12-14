import Rule30.CompassPilotDigits

/-!
No test of launch boundaries is needed. Read successive pairs in
fixed disjoint time intervals and keep one previous letter on Ring.
The initial Ring head needs only ticks zero and one at site 15.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)
open Plan (pilot)

abbrev Tape := Nat → Option Bool

def queue (q : Queue.Panel) (x : Row) : Tape :=
  fun n => letter (inputs q x (3*n))

def ring (x : Row) : Tape
  | 0 => Ring.Sensor.head (Ring.Sensor.column x)
  | n+1 => (ring x n).bind fun b => followingBit b (inputs HeadPilot.q x (4*n))

theorem nextDrop (w : Word) (n : Nat) : w.drop (n+1)=(w.drop n).tail := by
  rw [←List.drop_drop]
  cases w.drop n <;> rfl

theorem atQ (q : Queue.Panel) (w : Word) (n : Nat) :
    queue q (q.deck 0 w) n=(w.drop n).head? := by
  rw [queue,Queue.Panel.deck,get (boardQ _ _),Queue.formula,Nat.pow_zero,Nat.one_mul]
  exact Q w true n

theorem installedQ (p : CTS.Program) (w : Word) (n : Nat) :
    queue (Queue.panel p) ((Queue.code p).row w) n=(w.drop n).head? := by
  rw [Queue.encoded]
  exact atQ ..

theorem atR (w : Word) (n : Nat) :
    ring (Ring.code.row w) n=(w.drop n).head? := by
  induction n with
  | zero => exact Ring.Sensor.first w
  | succ n ih =>
    rw [ring,ih,nextDrop]
    cases e : w.drop n with
    | nil => rfl
    | cons b v =>
      rw [Ring.encoded,Ring.row,get (boardR _),Ring.launch,Ring.scale,Nat.mul_zero,
        Nat.pow_zero,Nat.one_mul]
      exact R w true n e

theorem firstTwo (w : Word) :
    let x := Ring.code.row w
    ring x 0=(if run x 0 15 then some false else if run x 1 15 then some true else none) := rfl

theorem gap (q : Queue.Panel) {k l : Nat} (h : k<l) {i : Nat} (v : i≤2^k) :
    date q k i<date q l 0 := by
  have t := (traversed q k i v).2.1
  have m : span q (k+1)≤span q l :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
  rw [begin] at t
  rw [begin]
  omega

theorem ordered (q : Queue.Panel) (n : Nat) (d : Nat) (h : 3≤d) :
    date q (d*n+1) (2^(d*n+1))<date q (d*n+2) 0 ∧
    date q (d*n+2) (2^(d*n+2))<date q (d*(n+1)+1) 0 := by
  rw [Nat.mul_succ]
  exact ⟨gap q (by omega) (Nat.le_refl _),gap q (by omega) (Nat.le_refl _)⟩

end Rule30.Rotor.Front.Pair.Compass.Pilot
