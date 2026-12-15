import Rule30.ForwardLoomSeamBeat

/-! Two consecutive zeros at site zero suffice without a phase
reference. Both earlier one-cell vetoes protect the clock forever. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def gapAt (x : Row) (t : Nat) := run x t 0=false ∧ run x (t+1) 0=false
def doubleLow (x : Row) := ∃t,gapAt x t
def firstGap (x : Row) (t : Nat) := gapAt x t ∧ ∀s<t,¬gapAt x s

theorem adjacent {x : Row} {t : Nat} (e : gapAt x t) :
    beat x (t/2)=false := by
  rw [beat]
  rcases show 2*(t/2)+1=t ∨ 2*(t/2)+1=t+1 by omega with h|h
  · rw [h];exact e.1
  rw [h];exact e.2

theorem Clocked.both {x : Row} (h : Clocked x) {j : Nat}
    (g : Watched.Control.First x (2*j)) :
    Missing x j ∧ firstGap x (2*j) := by
  have u := h.mark g
  refine ⟨u,⟨((alarm_iff _).mp g.1).1,u.1⟩,fun s r e => ?_⟩
  exact Bool.false_ne_true ((adjacent e).symm.trans (u.2 _ (by omega)))

theorem off {w : Word} {i : Nat} (h : first false w=some i) :
    Missing (seed w) (10*i+10) ∧ firstGap (seed w) (date i) := by
  have t := (report h).1
  have l : date i=2*(10*i+10) := by unfold date shift;omega
  rw [l] at t ⊢
  exact (stationary w).both t

theorem on {w : Word} (h : first false w=none) :
    (∀j,beat (seed w) j=true) ∧ ¬doubleLow (seed w) := by
  have v := (stationary w).intact (silent h)
  refine ⟨v,?_⟩
  rintro ⟨_,e⟩
  exact Bool.false_ne_true ((adjacent e).symm.trans (v _))

def edited (x : Row) (t s : Nat) :=
  if s<t then run x s else run (changeOne (run x t)) (s-t)

theorem keep (k l t : Nat) (e : t=early k ∨ t=actual k) (j : Nat) :
    edited (seed (positive k l)) t (2*j+1) 0=true := by
  rw [edited]
  split
  · rename_i c
    have a := (off (active k l)).1
    exact a.2 j (by unfold early actual at e;omega)
  rename_i c
  suffices r : ∃b : Bool,changeOne (run (seed (positive k l)) t)=
      run (seed (trials k l b b)) t by
    obtain ⟨b,h⟩ := r
    rw [h,←run_add,Nat.add_sub_of_le (by omega)]
    exact (on (miss k l b)).1 j
  rcases e with rfl|rfl
  · exact ⟨true,(earlier k l).2⟩
  exact ⟨false,(later k l).2⟩

end Rule30.ForwardLoom.Seam
