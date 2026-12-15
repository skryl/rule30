import Rule30.DoubleTapeThreeTandemSource

/-!
Step simulation at both entry labels, using the one-pin encoding
and the same stationary detector for every pair of naturals.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Machine
open Rule30.Two
set_option Elab.async false

private theorem sleeping (x y : Nat) (zero : y=0) :
    Two.step program ⟨.sleep,x,y⟩=⟨.sleep,x,y⟩ := by
  subst y
  rfl

private theorem dead {c : Config PC} (h : stopped program c) : c.pc=.done := by
  unfold stopped at h
  cases e : c.pc <;> rw [e] at h <;> cases h

def sim : Realizes program Bank.alarm where
  Rel := Rel
  finish := by
    intro c z r h
    cases r with
    | @done u q e => exact ⟨9292,(quiet u q _).mpr ⟨rfl,e⟩⟩
    | _ => cases dead h
  advance := by
    intro c z r live
    cases r with
    | first u => exact first u
    | second h => exact second h
    | third h => exact third h
    | fourth h => exact fourth h
    | done => exact False.elim (live rfl)
    | @sleep u q h t =>
      refine ⟨1,by decide,?_,?_⟩
      · rw [sleeping _ _ (apart h),←run_add]
        exact Rel.sleep h _
      intro i _ a
      rw [←run_add,quiet] at a
      exact h a.2

theorem launch (x y : Nat) :
    sim.Rel ⟨.first,x,y⟩ ((Bytes.code 2).row (Bytes.source x y)) := by
  rw [Bytes.physical]
  have a := Rel.first (Bytes.pair x y)
  simp only [Bytes.pair,Bytes.amount] at a
  exact a

theorem late (x y : Nat) :
    sim.Rel ⟨.second,x,y⟩ ((Bytes.code 0).row (Bytes.source x y)) := by
  rw [Bytes.physical]
  have a := Rel.second (u:=Bytes.pair x y) (q:=0) (Or.inl rfl)
  rw [show delay 0=0 by rfl,run] at a
  simp only [middle,Bytes.pair,Bytes.amount] at a
  exact a

theorem correct (x y : Nat) :
    Halts (Two.step program) (stopped program) ⟨.first,x,y⟩ ↔
      Bank.alarm.eventually ((Bytes.code 2).row (Bytes.source x y)) :=
  sim.correct (launch x y)

theorem alternate (x y : Nat) :
    Halts (Two.step program) (stopped program) ⟨.second,x,y⟩ ↔
      Bank.alarm.eventually ((Bytes.code 0).row (Bytes.source x y)) :=
  sim.correct (late x y)

theorem classification (x y : Nat) :
    Halts (Two.step program) (stopped program) ⟨.first,x,y⟩ ↔ min x 2≤y := by
  rw [correct]
  exact ⟨fun ⟨_,h⟩ => ((Bytes.exact_time _ _ _).mp h).2,
    fun le => ⟨_,(Bytes.exact_time _ _ _).mpr ⟨rfl,le⟩⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Machine
