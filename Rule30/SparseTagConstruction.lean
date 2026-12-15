import Rule30.SparseTagView

/-!
The complete construction interface for the sparse table. Reports
in the source are compared with the stationary physical detector.
The passive finite reader computes the source frame using a copy
of the initial input. Its calculation never enables the detector.
-/
namespace Rule30.SparseTag.Preview

open HiddenTile.Balance (detector arrival)

def Rel (s : Frame) (x : Row) :=
  ∃ w d, prior w d ∧ s=stage w d ∧ x=snapshot w d

def ticks (s : Frame) :=
  if target.sees s.q s.cells then 1+20000*bound s.cells.length
  else span s.cells.length

theorem ticksPos (s : Frame) : 0<ticks s := by
  unfold ticks span
  split <;> omega

theorem onTime {w : Bits} {d : Nat} (p : prior w d) (a : target.reports (stage w d)) :
    ∃ j≤ticks (stage w d), detector.fires (run (snapshot w d) j) := by
  have f := reachesAt a
  have g := timely p f
  have e := date f
  have h := roomAt w d
  refine ⟨arrival (packets w)-age w.length d,?_,?_⟩
  · unfold Plan.Target.reports at a
    rw [ticks,if_pos a]
    unfold fence at e
    omega
  rw [snapshot,←run_add,Nat.add_sub_of_le (by omega)]
  exact ((intact w).first f).1

theorem offTime {w : Bits} {d : Nat} (p : prior w d) (a : ¬target.reports (stage w d)) :
    run (snapshot w d) (ticks (stage w d))=snapshot w (d+1) ∧
      ∀ j<ticks (stage w d), ¬detector.fires (run (snapshot w d) j) := by
  unfold Plan.Target.reports at a
  rw [ticks,if_neg a,width]
  constructor
  · rw [snapshot,snapshot,step,run_add]
  intro j l
  rw [snapshot,←run_add]
  by_cases u : Reaches (CTS.initial program w)
  · intro hit
    have f := ((intact w).first u).2 _ hit
    have := (date u).1
    have x := timely (past p a) u
    rw [step] at x
    omega
  exact (intact w).quiet u _

def construction : target.Construction (id : Bits → Bits) where
  enc := code
  det := detector
  Rel := Rel
  init := by
    intro w
    refine ⟨w,0,fun _ h => by omega,rfl,?_⟩
    rw [snapshot,initial];rfl
  read := observe
  complete := by
    rintro s x ⟨w,d,p,rfl,rfl⟩
    exact ⟨sufficient w d,eventually p (Nat.le_refl _)⟩
  sound := by
    rintro s x ⟨w,d,p,rfl,rfl⟩ r v h
    exact unique p h
  ticks := ticks
  positive := ticksPos
  hit := by
    rintro s x ⟨w,d,p,rfl,rfl⟩ a
    exact onTime p a
  advance := by
    rintro s x ⟨w,d,p,rfl,rfl⟩ a
    have g := offTime p a
    exact ⟨⟨w,d+1,past p a,rfl,g.1⟩,g.2⟩

theorem viaPlan (w : Bits) :
    Reaches (CTS.initial program w) ↔ detector.eventually (code.row w) :=
  construction.correct w

theorem nonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
      (fun w => detector.eventually (code.row w)) :=
  SparseTag.nonregular (fun _ _ => (viaPlan _).symm)

end Rule30.SparseTag.Preview
