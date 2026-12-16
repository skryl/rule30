import Rule30.PentaKeelPatch

/-! All visits use the suffix beginning at the eventual service ray.
Every cell to its west can hold arbitrary independent equipment. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word)
open Sail (panel ray)
set_option Elab.async false

def edge (m : Nat) := panel.tap (rank m)

def Has (x : Row) (w : Word) := ∀j≥edge w.length,x j=board w j

theorem preserved {x : Row} {w : Word} (a : Has x w) (t : Nat) (i : Int)
    (h : edge w.length+↑t≤i) : run x t i=run (board w) t i := by
  apply light_cone
  intro j s _
  exact a j (by omega)

variable (p : CTS.Program) (w : Word)
local notation "X" => board w

theorem monotone (x : Row) (i n : Nat) (l : i≤n) :
    ray (state p x n).j≤ray (state p x i).j := by
  induction n with
  | zero => rw [show i=0 by omega];exact Int.le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|b
    · exact Int.le_refl _
    refine Int.le_trans ?_ (ih (by omega))
    unfold state
    cases g : alarm (walk p x n)
    · exact (causal p _ _ g).2.2.2.2
    rw [stopped p x g];exact Int.le_refl _

theorem east (i : Nat) :
    edge w.length+↑(32*walk p X i)≤site (walk p X i) := by
  rcases Nat.le_total i (ready w.length) with l|l
  · have h := monotone p X _ _ l
    rw [launch] at h
    rw [edge,←where_at,site]
    exact Int.add_le_add_right h _
  rw [oneRay p w i l];exact Int.le_refl _

variable {x : Row} {v : Word}

theorem track (h : Has x v) (i : Nat) :
    walk p x i=walk p (board v) i := by
  induction i with
  | zero => rw [walk,walk]
  | succ i ih =>
    rw [walk,walk.eq_2 p (board v) i,ih]
    rw [bit,preserved h _ _ (east p v i)]
    rfl

theorem record (h : Has x v) (i : Nat) :
    sample p x i=sample p (board v) i := by
  rw [sample,sample,track p h,bit,preserved h _ _ (east p v i)]
  rfl

theorem interchangeable (h : Has x v) :
    detects p x ↔ ∃k,HiddenTile.Ivy.Fifo.line p v k=[] := by
  rw [←source]
  simp only [detects,track p h]

end Rule30.Penta.Keel
