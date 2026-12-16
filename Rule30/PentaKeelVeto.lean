import Rule30.PentaKeelShift

/-! Flip one physical cell of a reached command. It changes the
interpretation of every pending masked symbol. Future symbols use
fresh masks from the changed orbit. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (k : Nat)

def arrival := walk p (strip.row w) (visit p w k)
def intervention := edited (strip.row w) (arrival p w k)

theorem reaches (h : line p w k≠[]) :
    Valid (arrival p w k) (issued w k (line p w k)) ∧
    site (arrival p w k)=edge w.length+↑(32*arrival p w k) := by
  have c := startAt p w k (Veil.earlier_live _ _ _ h)
  rw [arrival,track p (installed _)]
  refine ⟨by rw [←c];exact valid ..,?_⟩
  exact oneRay p w _ (by rw [visit];have := growth p w k h;omega)

theorem swapped (h : line p w k≠[]) :
    Valid (arrival p w k) (issued (invert w) k (invert (line p w k))) ∧
    Signal (invert w) (arrival p w k) (intervention p w k) := by
  have b : w≠[] := by
    by_cases e : k=0
    · subst k;exact h
    exact Veil.earlier_live _ _ _ h 0 (by omega)
  rw [invertJob b]
  exact ⟨(reaches p w k h).1,switch b (installed w) (reaches p w k h).2⟩

theorem complement (h : line p w k≠[]) :
    reports p (intervention p w k) (arrival p w k) ↔
    ∃i,line (shift p k) (invert (line p w k)) i=[] :=
  correct p (swapped p w k h).2 (swapped p w k h).1

def altered (j : Nat) := follow p (intervention p w k) (arrival p w k)
  (span p k (invert (line p w k)) j)

theorem control (h : line p w k≠[]) (j : Nat)
    (a : line (shift p k) (invert (line p w k)) j≠[]) :
    intervention p w k (altered p w k j)=
      (line (shift p k) (invert (line p w k)) j).head?.getD false := by
  obtain ⟨u,b⟩ := swapped p w k h
  have d := project p b u j (Veil.earlier_live _ _ _ a)
  obtain ⟨c,v,e⟩ := List.exists_cons_of_ne_nil a
  rw [e] at d ⊢
  exact head b (following ..) d

theorem stationaryDate (h : line p w k≠[]) :
    alarm (arrival p w k)=false ∧
    intervention p w k (arrival p w k)=(!bit (strip.row w) (arrival p w k)) := by
  constructor
  · rw [arrival,track p (installed _)]
    exact before p w k h
  · rw [intervention,edited,edit,change,if_pos rfl]
    rfl

end Rule30.Penta.Keel
