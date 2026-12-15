import Rule30.CompassQueueFlareGroveVisit

/-! The position of the first test is a strictly increasing
function of the depth, using only the input length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)

theorem lower (d r m : Nat) : 2^d*r+m ≤ rounds d r m := by
  cases d <;> simp [rounds]

theorem late (d : Nat) : 2^d+2^d ≤ base d := by
  have l := lower d 1 (2^d)
  rw [Nat.mul_one] at l
  exact Nat.le_trans l (Nat.le_add_right _ _)

theorem fresh (d i : Nat) {w : Word} (h : w.length=2^d) :
    (input d w).length≤stepAt (base d+i) := by
  have g := late d
  rw [length _ h,stepAt];omega

theorem roundsMono (d : Nat) {r m s n : Nat} (a : r≤s) (b : m≤n) :
    rounds d r m ≤ rounds d s n := by
  induction d generalizing r s with
  | zero => exact Nat.add_le_add a b
  | succ d ih =>
    rw [rounds,rounds]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ a) b)
      (ih (Nat.mul_le_mul_left _ a))

theorem larger (d : Nat) : base d<base (d+1) := by
  have h := roundsMono d (show 1≤3*1 by decide)
    (show 2^d≤2^(d+1) by rw [Nat.pow_succ'];omega)
  rw [base,base,rounds,half]
  have a := Nat.zero_le (2^(d+1))
  omega

theorem strict {d e : Nat} (l : d<e) : base d<base e := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : d=e
    · subst d;exact larger e
    exact Nat.lt_trans (ih (by omega)) (larger e)

theorem recoverDepth {d e : Nat} (h : base d=base e) : d=e := by
  rcases Nat.lt_trichotomy d e with l|g|l
  · exact False.elim ((Nat.ne_of_lt (strict l)) h)
  · exact g
  exact False.elim ((Nat.ne_of_lt (strict l)) h.symm)

theorem depth (d : Nat) : 0<2^d := Nat.pow_pos (by decide)

theorem enough (d : Nat) : 2^d≤base d := by
  have h := late d
  have a := depth d
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
