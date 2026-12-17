import Rule30.RecurrentRangeControl
import Rule30.TraceShiftReturn

/-!
The recurrent prefix cannot be the beginning of a clock of bounded
period on all longer prefixes. This applies at every time, for every
eastern continuation of the controller, with a uniform finite bound
on the position of a witness.
-/
namespace Rule30.Recurrent.Depth
open Routing.Op TraceShift
open Diagonal.Packets.Spatial (Repeats)

variable {x : Row} {a : Int} {n p : Nat}

theorem seam : ground (-2) ≠ ground (-12240) := by decide +kernel

theorem obstruction (h : LeftEq x ground) (l : (n:Int) ≤ a) :
    ¬ Repeats x a n := by
  rintro ⟨s,q,hq,e,r⟩
  have u := extend r (-2) (by omega) 272
  have v := extend r (-12240) (by omega) 272
  have w : (-2:Int) - ↑(272*q:Nat) < -272 := by omega
  rw [h _ (by omega), h _ (by omega)] at u v
  apply seam
  rw [←u, ←v, show (-12240:Int)-↑(272*q:Nat) = -2-↑(272*q:Nat)-12238 by omega]
  exact (periodic _ w).symm

def span (p : Nat) := 2^(26*p)+19*p+1

theorem separate (h : LeftEq x ground) (hp : 0<p) :
    ∃ i : Nat, i < span p ∧ frame x p i ≠ x i := by
  apply Classical.byContradiction
  intro g
  have e (j : Int) (hj : j<span p) : frame x p j=x j := by
    by_cases v : j<0
    · rw [field h p j v,h j v]
    have f : ¬ frame x p j.toNat ≠ x j.toNat :=
      fun r => g ⟨_,by omega,r⟩
    rwa [Int.toNat_of_nonneg (by omega),Classical.not_not] at f
  have r : Returns x (↑(2^(26*p):Nat)) (19*p) (13*p) 0 := by
    intro i hi
    rw [Nat.zero_add,Ruler.origin,Ruler.frame,show i+↑(13*p:Nat) = i+↑(19*p:Nat)-6*↑p by omega]
    exact e _ (by unfold span;omega)
  have o := r.bound (by omega)
  rw [Ruler.origin,TraceShift.reach,show max (2*(13*p)) (19*p)=26*p by omega] at o
  exact obstruction h (by omega) o

theorem later (h : LeftEq x ground) (k : Nat) (hp : 0<p) :
    ∃ i : Nat, i < span p ∧ frame x (k+p) i ≠ frame x k i := by
  rw [frame_add]
  exact separate (field h k) hp

theorem monotone (h : p ≤ n) : span p ≤ span n := by
  have b : 2^(26*p) ≤ 2^(26*n) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold span
  omega

open Range

theorem back {a b : Bool} (h : Range.Ready x a b) (k : Nat) :
    Range.Ready (frame x (32*k)) a b := by
  have t := h.forever (2*k)
  rwa [show 16*(2*k)=32*k by omega,
    decide_eq_false (show 2*k%2≠1 by omega),Bool.xor_false] at t

theorem agree_low {a b : Bool} (h : Range.Ready x a b) (k i : Nat) (hi : i<size) :
    frame x (32*k) i=x i := by
  have r : (pattern a b).testBit i=frame x (32*k) (0+(i:Int)) := (back h k).2 i hi
  have s : (pattern a b).testBit i=x (0+(i:Int)) := h.2 i hi
  simpa using r.symm.trans s

/-- At arbitrarily late visits a finite strip past the returning state
has as many distinct configurations as requested. All are on one orbit.
Neither an edge measurement nor a different startup time is needed. -/
theorem distinct {a b : Bool} (h : Range.Ready x a b) (start count j k : Nat)
    (lt : j<k) (stop : k≤count) :
    ∃ i : Nat, size ≤ i ∧ i < span (32*count) ∧
      frame x (32*(start+j)) i ≠ frame x (32*(start+k)) i := by
  obtain ⟨i,l,g⟩ := later h.1 (32*(start+j)) (p:=32*(k-j)) (by omega)
  rw [show 32*(start+j)+32*(k-j)=32*(start+k) by omega] at g
  refine ⟨i,?_,Nat.lt_of_lt_of_le l (monotone (by omega)),Ne.symm g⟩
  apply Nat.le_of_not_gt
  intro hi
  exact g ((agree_low h _ _ hi).trans (agree_low h _ _ hi).symm)

end Rule30.Recurrent.Depth
