import Rule30.CompassQueueFlareRunwayBarrierBound

/-! Command three can still make a permanent difference. Therefore
four is the sharp uniform exclusion index at the common sensor. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Tower.Sentry.Canal.East (position Responds)
open Quick.Seven.Library.Steer.Barrier (reads)

theorem third :
    let c := Zero.host false branch
    c.E+3545=launch (3*3) [true] ∧ position c (3*3) 3545=7140 ∧
    Responds (run c.x (c.P*3545)) (position c (3*3) 3545) 2593 20236 := by
  have u : Zero.host false branch=q := by
    rw [Zero.host,Programs.arranged]
    rfl
  dsimp only
  rw [u]
  have j : position q (3*3) 3545=7140 := by
    rw [position,show 3*3+1=10 from rfl,childTap]
    rfl
  refine ⟨rfl,j,?_⟩
  rw [j]
  let x := run (start branch) 7090
  let y := Copy.flip x 7140
  refine ⟨y,?_,20236,Nat.le_refl _,?_⟩
  · intro i h
    rw [show q.x=start branch from rfl,show q.P*3545=7090 from rfl]
    change x i=Copy.flip x 7140 i
    rw [Copy.flip,if_neg (by omega)]
  have a : alarm.fires (run x 20236) := by
    rw [show x=run (start branch) 7090 from rfl,←run_add,Runway.exact]
    decide
  have z : ¬alarm.fires (run y 20236) := by
    have d := descentVeto.2.2.2.2 27326
    rw [Duet.edit,if_neg (by decide)] at d
    exact d
  apply Classical.byContradiction
  intro e
  apply z
  apply (reads alarm (x:=run x 20236) _).mp a
  intro i _ h
  exact Classical.byContradiction (fun f => e ⟨i,h,f⟩)

theorem sharp :
    let c := Zero.host false branch
    c.E+3545=launch 9 [true] ∧
    Responds (run c.x (c.P*3545)) (position c 9 3545) 2593 20236 ∧
    (∀ b s i u v,4≤i → (Zero.host b s).E+u=launch (3*i) v → v≠[] →
      ∀ d,¬Responds (run (Zero.host b s).x ((Zero.host b s).P*u))
        (position (Zero.host b s) (3*i) u) 2593 d) :=
  ⟨third.1,third.2.2,fun _ _ _ _ _ l h e => neverReturns l h e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
