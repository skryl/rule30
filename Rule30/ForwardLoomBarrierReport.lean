import Rule30.ForwardLoomBarrierWall

/-! A threshold or higher score admits a complete decision at
a bounded spatial cut. No condition on cells beyond that cut is
needed at any later tick. -/
namespace Rule30.ForwardLoom.Barrier.Locked
open HiddenTile Weave
open Scale (detector pin stop)

variable {X : Nat → Row} {B : Int} {w : Script} {k : Nat} {s : Bool}

theorem opening (a : Locked X B w k s) :
    Balance.Open (run (closing X (stop w k)) 635) := by
  intro i l
  rw [a.shared _ (by omega)]
  exact a.load.passed a.input a.late i l

theorem edge (a : Locked X B w k s) :
    run (closing X (stop w k)) 635 612=true ↔ k<score w s := by
  rw [a.shared _ (by omega),a.load.edge a.input a.late]

theorem final (a : Locked X B w k s) (t : Nat) :
    detector.fires (run (closing X (stop w k)) t) ↔ t=1247 ∧ k<score w s := by
  by_cases g : t<635
  · have h := Balance.before (T:=23) (by omega) a.wait a.opening (by omega : 23≤t+23) g
    simp [h,show t≠1247 by omega]
  have y := a.opening.exact (t-635)
  rw [←run_add,Nat.add_sub_of_le (by omega),a.edge] at y
  rw [y];omega

theorem shield (a : Locked X B w k s) :
    ∀ i< -40,X (stop w k-23+1271) i=Balance.west i := by
  intro i l
  have g := a.opening.finish.wall i l
  have := a.span
  rw [←run_add,←run_add] at g
  rw [a.path.window _ _ _ (by omega)]
  exact g

theorem report (a : Locked X B w k s) (t : Nat) :
    detector.fires (X t) ↔ t=stop w k+1224 ∧ k<score w s := by
  have u : 23≤stop w k := by unfold stop;omega
  have := a.span
  by_cases l : t+23≤stop w k
  · have h := a.path.approach a.load a.input a.late a.room l
    simp [h,show t≠stop w k+1224 by omega]
  by_cases f : t≤stop w k-23+1271
  · have g := a.path.physical (stop w k-23) (t:=t-(stop w k-23)) (by omega)
    rw [Nat.add_sub_of_le (by omega),show X (stop w k-23)=closing X (stop w k) from rfl,a.final] at g
    rw [g];omega
  have g := a.path.rest (by omega) a.shield (t-(stop w k-23+1271))
  rw [Nat.add_sub_of_le (by omega)] at g
  simp [g,show t≠stop w k+1224 by omega]

end Rule30.ForwardLoom.Barrier.Locked
