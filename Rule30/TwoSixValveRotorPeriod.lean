import Rule30.TwoSixValveRotorInput
import Rule30.DoubleTapeBand

/-!
The full register patch returns, regardless of any additional
lower tail. The common return time depends only on the field
width and is polynomial in the initial counter magnitudes.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)
open Rule30.Rotor.Front.Pair.Compass.DoubleTape (Returns)
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped (density)

def period (w : Nat) := 64*4^((span w+2)/3)
def atTime (w n a : Nat) := period w*n+a

theorem enough (w : Nat) : 64≤period w :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem cost (x y : Nat) : period (width x y)≤64*(8*max 1 (max x y))^12 := by
  have g : 2^(max x y).log2≤max 1 (max x y) := by
    generalize max x y=m
    cases m with
    | zero => simp
    | succ m => exact Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero _)) (Nat.le_max_right ..)
  have l : (span (width x y)+2)/3≤6*((max x y).log2+3) := by unfold span width;omega
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<4) l)
  rw [show 4=2^2 by decide,←Nat.pow_mul,show 2*(6*((max x y).log2+3))=
    (3+(max x y).log2)*12 by omega,Nat.pow_mul,Nat.pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 g) 12

variable {u : Row} {x y w : Nat}

theorem Installed.returns (h : Installed u x y w) :
    Returns u (-(span w:Int)) (period w) := by
  have g : Returns u 0 64 := by
    intro j l
    have r := h.head.restore 1 j.toNat
    have s := h.head j.toNat
    simpa only [Int.zero_add,Int.toNat_of_nonneg l,Nat.mul_one] using r.symm.trans s
  have f := density g (by decide) ((span w+2)/3)
  intro j l
  exact f _ (by omega)

theorem Installed.lap (h : Installed u x y w) (n : Nat) :
    Installed (frame u (period w*n)) x y w := by
  have q (j : Int) (l : -(span w:Int)≤j) : frame u (period w*n) j=u j :=
    by simpa only [Nat.add_zero,Ruler.origin] using h.returns.repeatAt n 0 j l
  have r : Held (frame u (period w*n)) (positive x) (positive y) := by
    intro j
    rw [q _ (by omega)]
    exact h.head j
  refine ⟨r,h.bound,?_,?_,?_⟩
  · intro i l
    rw [q _ (by unfold span page;omega)]
    exact h.guard i l
  · intro i e j l
    rw [q _ (by unfold loc span page;omega)]
    exact h.pair i e j l
  intro i l
  rw [q _ (by unfold loc span page;omega)]
  exact h.last i l

end Rule30.Two.Six.Valve.Rotor
