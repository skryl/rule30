import Rule30.ForwardLoomBobbinChain

/-! Exact exhaustion dates and the permanent survival branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chain
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Depth (Open)

def Safe (s : State) := s.write=4 ∧ Open s.ones

instance (s : State) : Decidable (Safe s) := by unfold Safe Open;infer_instance

theorem eternal {s : State} {n : Nat} (h : Safe (advance s n)) :
    ¬drains s := by
  rw [advance.eq] at h
  rw [Depth.drop _ n]
  rintro ⟨k,e⟩
  generalize turns s n=u at *
  cases u with
  | mk p xs =>
    have a : p=4 := h.1
    subst p
    exact Depth.survives xs h.2 k e

theorem negative (b : Bool) (k : Nat) : line source (tape b b) k≠[] := by
  intro h
  have t := (halt _).mp ⟨k,h⟩
  rw [Depth.drop _ 2,tape,transduction,(setup b b).2.2.1] at t
  exact eternal (n:=if b then 25 else 9) (by cases b <;> decide +kernel) t

theorem left : span (initial false true) 27=1916 ∧ row false true 27=[false,false] := by
  decide +kernel

theorem right : span (initial true false) 21=1973 ∧ row true false 21=[false] := by
  decide +kernel

theorem exhaust (x y : Bool) (t : Nat) :
    line source (tape x y) t=[] ↔ (x ^^ y)=true ∧ (if x then 1974 else 1918)≤t := by
  cases x <;> cases y
  · exact iff_of_false (negative false _) (by simp)
  · have e := atRow false true 27
    rw [atTime,left.1,left.2] at e
    have a : line source (tape false true) 1917=[false] := by rw [tick,e];rfl
    have b : line source (tape false true) 1918=[] := by rw [tick,a];rfl
    simpa using Logic.first (tape false true) (n:=1917) (by rw [a];simp) b t
  · have e := atRow true false 21
    rw [atTime,right.1,right.2] at e
    have b : line source (tape true false) 1974=[] := by rw [tick,e];rfl
    simpa using Logic.first (tape true false) (n:=1973) (by rw [e];simp) b t
  exact iff_of_false (negative true _) (by simp)

end Rule30.ForwardLoom.Bobbin.Fifo.Chain
