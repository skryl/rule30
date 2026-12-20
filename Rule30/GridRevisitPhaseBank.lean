import Rule30.GridRevisitPhaseInput
import Rule30.TransitLagWrite

/-!
An unbounded register for the period-34 command field. The reference
has a prescribed two-cell eastern boundary. Its western part runs the
actual Rule 30 update. This file establishes the digital law. The next
file realizes it on finite ordinary rows with the physical pulse.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Bank
open HiddenTile HiddenFollow.Phase
open Ruler.Tapped.Flow (Digital)

def edgeBits (t : Nat) : Row := fun i => (pair (18+t)).testBit i.toNat

def reference : Nat → Row
  | 0 => fun i => if i<0 then false else edgeBits 0 i
  | t+1 => fun i =>
    if i<0 then localRule (reference t i) (reference t (i+1)) (reference t (i+2))
    else edgeBits (t+1) i

def phase (n : Nat) := reference (34*n)

theorem east (t : Nat) (i : Int) (u : 0≤i) : reference t i=edgeBits t i := by
  cases t <;> simp only [reference,if_neg (Int.not_lt.mpr u)]

theorem next (t : Nat) (i : Int) (u : i<0) :
    reference (t+1) i=localRule (reference t i) (reference t (i+1)) (reference t (i+2)) :=
  if_pos u

theorem leading (t : Nat) :
    reference t (-2*↑t)=true ∧ ∀i : Int, i< -2*↑t → reference t i=false := by
  induction t with
  | zero => exact ⟨by decide,fun i h => if_pos (by omega)⟩
  | succ t ih =>
    constructor
    · rw [next _ _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega),
        show -2*↑(t+1:Nat)+2=(-2:Int)*↑t by omega,ih.1]
      rfl
    intro i h
    rw [next _ _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem different {a b : Nat} (l : a<b) : phase a≠phase b := by
  intro h
  have u := (leading (34*b)).1
  rw [←show reference (34*a)=reference (34*b) from h,
      (leading (34*a)).2 _ (by omega)] at u
  contradiction

theorem periodic (t n : Nat) (i : Int) (l : 0≤i) :
    reference (t+34*n) i=reference t i := by
  rw [east _ _ l,east _ _ l,edgeBits,edgeBits,pair,pair,
      show (18+(t+34*n))%34=(18+t)%34 by omega]

theorem existsDigit (i : Nat) :
    ∃j,j<0 ∧ Rightmost (phase (2^i)) (phase 0) j := by
  have e (k : Int) (l : 0≤k) : phase (2^i) k=phase 0 k := by
    simpa only [Nat.zero_add,Nat.mul_zero,phase] using periodic 0 (2^i) k l
  obtain ⟨j,q⟩ := exists_rightmost (r:= -1)
    (Ne.symm (different (Nat.two_pow_pos i))) (fun k h => e k (by omega))
  exact ⟨j,Int.lt_of_not_ge (fun u => q.1 (e _ u)),q⟩

noncomputable def tap (i : Nat) : Int := Classical.choose (existsDigit i)
theorem west (i : Nat) : tap i<0 := (Classical.choose_spec (existsDigit i)).1

theorem shift (i t : Nat) :
    Rightmost (reference (t+34*2^i)) (reference t) (tap i) := by
  induction t with
  | zero =>
    rw [Nat.zero_add]
    exact (Classical.choose_spec (existsDigit i)).2
  | succ t ih =>
    rw [show t+1+34*2^i=t+34*2^i+1 by omega]
    constructor
    · rw [next _ _ (west i),next t _ (west i),ih.2 (tap i+1) (by omega),ih.2 (tap i+2) (by omega)]
      simpa only [localRule,ne_eq,Bool.xor_left_inj] using ih.1
    intro j u
    by_cases e : j<0
    · rw [next _ _ e,next t _ e,ih.2 _ u,ih.2 _ (by omega),ih.2 _ (by omega)]
    rw [show t+34*2^i+1=t+1+34*2^i by omega]
    exact periodic _ _ _ (by omega)

theorem grows (i : Nat) : tap (i+1)<tap i := by
  have h := shift i 0
  have g := shift i (34*2^i)
  have u := shift (i+1) 0
  rw [Nat.zero_add] at h u
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two] at u
  by_cases eq : tap (i+1)=tap i
  · rw [eq] at u
    exact False.elim (u.1 ((by decide : ∀a b c : Bool,a≠b → b≠c → a=c) _ _ _ g.1 h.1))
  apply Int.lt_of_not_ge
  intro v
  exact u.1 ((g.2 _ (by omega)).trans (h.2 _ (by omega)))

theorem bound (i : Nat) : -68*↑(2^i:Nat)≤tap i := by
  apply Int.le_of_not_gt
  intro l
  have h := shift i 0
  rw [Nat.zero_add] at h
  exact h.1 (((leading (34*2^i)).2 _ (by omega)).trans
    ((leading 0).2 _ (by have := west i;omega)).symm)

noncomputable def bank (n i : Nat) := phase n (tap i)

theorem digital (a : Nat) : Digital (fun n i => bank (a+n) i) := by
  intro i n
  dsimp only
  rw [←Nat.add_assoc,bank,bank,phase,phase,Nat.mul_add 34 (a+n)]
  exact Bool.eq_not_of_ne (shift i (34*(a+n))).1

end Rule30.Grid.Revisit.PhaseCounter.Bank
