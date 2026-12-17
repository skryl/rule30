import Rule30.RecurrentRangeControl

/-!
Loading a long state from a small seed. The western half-line is
autonomous. The other side of the cone needs exactly seven additional
cells per 13 ticks. No eastern boundary is assumed during the update.
-/
namespace Rule30.Recurrent.Range.Boot
open Packet Plan.Packed Routing.Op

def width (n : Nat) := size + 7*n
def advance (n z : Nat) := evolve (tape z) 13 &&& ones (width n)

def reaches (w : Nat) : Nat → Nat → Bool
  | 0, z => agree size z w
  | n+1, z => decide (0 < z) && reaches w n (advance n z)

variable {x : Row} {z w n : Nat}

theorem pass (h : LeftEq x ground) (r : Has x 0 (width (n+1)) z) :
    Has (turn x) 0 (width n) (advance n z) := by
  have c : Has x (-19) 19 280326 := present.other h
  have a : Has x (-19) (19 + width (n+1)) (tape z) := c.append r
  have b := a.after (m:=width n) 13 (by unfold width; omega)
  intro i hi
  rw [advance,Nat.testBit_and,b _ hi,turn]
  simp only [ones_bit,decide_eq_true hi,Bool.and_true]
  congr 1
  omega

theorem passed (h : LeftEq x ground) (r : Has x 0 (width n) z)
    (a : reaches w n z=true) : Has (frame x n) 0 size w := by
  induction n generalizing x z with
  | zero =>
    rw [frame_zero]
    exact r.replace (by unfold width; omega) a
  | succ n ih =>
    rw [reaches,Bool.and_eq_true] at a
    rw [Nat.add_comm,frame_add,frame_step,frame_zero]
    exact ih (left h) (pass h r) a.2

def bits (a b : Bool) : Nat :=
  89 ||| ((if a then 1 else 0) <<< 9) ||| ((if b then 1 else 0) <<< 10)

def small (a b : Bool) := seed 11 (bits a b)

theorem setup : ∀ a b, let x := small a b
    x 9=a ∧ x 10=b ∧ step x 9=(a || b) := by
  decide +kernel

theorem blank (a b : Bool) (j : Int) (h : 11 ≤ j) : small a b j=false :=
  seed_right 11 _ j h

theorem atStart (a b : Bool) (m : Nat) : Has (small a b) 0 m (bits a b) := by
  have t : ∀ a b, bits a b < 2^11 := by decide +kernel
  intro i hi
  by_cases u : i<11
  · exact seed_word 11 _ i u
  rw [blank _ _ _ (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (t a b)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.Recurrent.Range.Boot
