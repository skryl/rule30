import Rule30.PentaKeelScan

/-! Only two prepared bits per initial position and one final pair.
The final service ray begins with the common input mask. Later masks
will be successive physical phases of that same ray. -/
namespace Rule30.Penta.Keel
open Sail (panel)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def salt (w : Word) := w.getLast?.getD false
def initial (w : Word) := w.map fun b => b ^^ salt w
def rank (m : Nat) := 2*m+1

def want (w : Word) (r : Nat) : Bool :=
  if r%2=0 then decide (r/2<w.length)
  else (initial w).getD (r/2) (salt w)

def load (w : Word) : Nat → Nat
  | 0 => 0
  | r+1 =>
    let s := load w r
    if mark s r=want w r then s else s+2^r

def seed (w : Word) := load w (rank w.length+1)
def board (w : Word) := panel.stream (seed w)

theorem flip (s r : Nat) : mark (s+2^r) r=(!mark s r) := by
  have a := panel.stride s r 1
  rw [Nat.mul_one,decide_eq_true (by decide : 1%2=1),Bool.xor_true] at a
  exact a

theorem keep (s i r : Nat) (l : i<r) : mark (s+2^r) i=mark s i := by
  have a := panel.periodic s r 1 _ (panel.decreasing l)
  rw [Nat.mul_one] at a
  exact a

theorem calibration (w : Word) (r : Nat) :
    load w r<2^r ∧ ∀i<r,mark (load w r) i=want w i := by
  induction r with
  | zero => simp [load]
  | succ r ih =>
    rw [load,Nat.pow_succ]
    split
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
      · exact h
      exact ih.2 _ e
    rename_i h
    refine ⟨by omega,?_⟩
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
    · rw [flip]
      exact (Bool.eq_not_of_ne (Ne.symm h)).symm
    rw [keep _ _ _ e]
    exact ih.2 _ e

theorem prepared (w : Word) (r : Nat) (l : r≤rank w.length) :
    mark (seed w) r=want w r := (calibration w _).2 r (by omega)

theorem continuation (w : Word) (i : Nat) (l : i≤w.length) :
    mark (seed w) (2*i)=decide (i<w.length) := by
  rw [prepared w _ (by unfold rank;omega),want,if_pos (by omega),
    show 2*i/2=i by omega]

theorem symbol (w : Word) (i : Nat) (l : i<w.length) :
    mark (seed w) (2*i+1)=(initial w)[i]'(by simp [initial,l]) := by
  rw [prepared w _ (by unfold rank;omega),want,if_neg (by omega),
    show (2*i+1)/2=i by omega,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [initial,l])]
  rfl

theorem calibrated (w : Word) : mark (seed w) (rank w.length)=salt w := by
  rw [prepared w _ (Nat.le_refl _),want,rank,if_neg (by omega),
    show (2*w.length+1)/2=w.length by omega,List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by simp [initial])]
  rfl

end Rule30.Penta.Keel
