import Rule30.DoubleRelaySplitProgram

/-!
Three Boolean operations on the two physical zero flags. These
formulas hold at every passage, for every allowed eastern tail.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split

variable {x : Row} {r y : Nat}

theorem Ready.xZero (h : Ready x r y) : x 20=decide (r=0) := by
  cases r with
  | zero => exact h.mark
  | succ r => exact h.blank _ (by omega) (by unfold line;omega)

theorem Ready.yZero (h : Ready x r y) (j : Int) (a : 17≤j) (b : j<20) :
    x j=decide (y=0) := by
  cases y with
  | zero =>
    rw [h.west _ (by unfold line;omega),bank,Contact.place,(Balance.loaded 0) _ (by omega)]
    rcases (show j=17 ∨ j=18 ∨ j=19 by omega) with rfl | rfl | rfl <;> rfl
  | succ y => exact h.blank _ (by omega) (by unfold line;omega)

theorem Ready.gates (h : Ready x r y) :
    let a := decide (r=0)
    let b := decide (y=0)
    run x 1 17=b ∧ run x 1 18=false ∧ run x 1 19=(a && !b) ∧
    run x 1 20=(a ^^ b) ∧ run x 2 18=(a || b) := by
  have s : x 16=false := by
    cases y
    · rw [h.west _ (by unfold line;omega)]
      rfl
    exact h.blank _ (by omega) (by unfold line;omega)
  have u : (x 20 || x 21)=decide (r=0) := by
    rw [h.xZero]
    cases r
    · rfl
    rw [h.blank _ (by omega) (by unfold line;omega)]
    rfl
  have g : run x 1 17=decide (y=0) ∧ run x 1 18=false ∧
      run x 1 19=(decide (r=0) && !decide (y=0)) ∧ run x 1 20=(decide (r=0) ^^ decide (y=0)) := by
    change localRule (x 16) (x 17) (x 18)=_ ∧ localRule (x 17) (x 18) (x 19)=_ ∧
        localRule (x 18) (x 19) (x 20)=_ ∧ localRule (x 19) (x 20) (x 21)=_
    unfold localRule
    rw [u,h.xZero,h.yZero 17 (by decide) (by decide),h.yZero 18 (by decide) (by decide),
        h.yZero 19 (by decide) (by decide),s]
    cases decide (r=0) <;> cases decide (y=0) <;> decide
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,by
    change localRule (run x 1 17) (run x 1 18) (run x 1 19)=_
    rw [g.1,g.2.1,g.2.2.1]
    cases decide (r=0) <;> cases decide (y=0) <;> decide⟩

theorem control (r y i : Nat) (a : i≤r) (b : i≤y) :
    let u := run (seed r y) (512*i)
    let p := decide (r=i)
    let q := decide (y=i)
    u 20=p ∧ u 19=q ∧ run u 1 19=(p && !q) ∧ run u 1 20=(p ^^ q) ∧ run u 2 18=(p || q) := by
  have h := live _ _ _ a b
  dsimp only
  rw [h.xZero,h.yZero _ (by decide) (by decide),h.gates.2.2.1,h.gates.2.2.2.1,h.gates.2.2.2.2]
  simp [show r-i=0 ↔ r=i by omega,show y-i=0 ↔ y=i by omega]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
