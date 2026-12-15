import Rule30.ForwardLoomForgeDriveLink

/-! Whole-future diagnostic on a single generated bit. Every
downstream inlet and outlet loses exactly the selected record. -/
namespace Rule30.ForwardLoom.Forge.Drive

variable {w : Word} {i k : Nat} {p : Int} (q : Unmarked w)

theorem off (w : Word) (i r : Nat) :
    (w.set i false)[r]?=some true ↔ r≠i ∧ w[r]?=some true := by
  rw [List.getElem?_set]
  split <;> rename_i g
  · simp_all
  by_cases u : r=i
  · subst r
    have e : w[i]?=none := List.getElem?_eq_none (by omega)
    simp [e]
  simp [u]

include q

theorem removed (i : Nat) : Unmarked (w.set i false) := by
  intro r h
  exact q r ((off _ _ _).mp h).2

theorem veto (g : w[i]?=some true) (e : ↑k-p=↑w.length+↑i)
    (m j t : Nat) :
    let τ := beat k m
    let x := run (board w) τ
    let z := run (set x (pin p (odd w.length) m) false) t
    (inlet z j≠[] ↔ ∃r,r≠i ∧ τ+t=period*(w.length+j+r)+16 ∧ w[r]?=some true) ∧
    (Active z j ↔ ∃r,r≠i ∧ τ+t=period*(w.length+j+r)+67 ∧ w[r]?=some true) := by
  dsimp only
  rw [remove q g e,←run_add,admits (removed q _),ready (removed q _),arriving,
    List.length_set]
  constructor <;> apply exists_congr <;> intro r <;> rw [off] <;>
    exact and_left_comm

end Rule30.ForwardLoom.Forge.Drive
