import Rule30.CompassBellCrestTempoFieldTapKey

/-! Interventions are separate experiments. The first pulse chooses
whether the copy of the Queue bit is read. The second pulse is
indispensable on every positive ordinary run. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
open Rule30.Rotor.Front.Pair.Compass.Queue
open Flare
open Five.Stock (flip)

variable {x : Row} {n : Nat} {p e c h : Bool}

theorem Active.switchControl (a : Active x n c h) :
    Active (flip x (Key.tap n+2)) n (!c) h := by
  have f := (toggles a.2).1
  rw [show Key.tap n+1+1=Key.tap n+2 by omega] at f
  exact ⟨a.1.alter (by unfold place;omega),f⟩

theorem Active.switchData (a : Active x n c h) :
    Active (flip x (Key.tap n+1+6)) n c (!h) :=
  ⟨a.1.alter (by unfold place;omega),(toggles a.2).2⟩

theorem Active.use (a : Active x n c h) :
    Field.uses x (Key.tap n+1) 6 ↔ c=true := by
  rw [Field.uses,a.ready.control.2.1,a.switchData.ready.control.2.1]
  cases c <;> cases h <;> decide

theorem Route.second (a : Route x n p e) :
    let j := Key.tap n
    let b := hit p e (x (j+13))
    let y := run x 8
    let z := Rule30.step (flip (run x 7) (j+1))
    run x 7 (j+1)=false ∧ y (j+7)=(!b) ∧ z=flip y (j+2) ∧
      Field.uses y (j+1) 6 ∧ ¬Field.uses z (j+1) 6 ∧
      run y 7 j=b ∧ run z 7 j=false := by
  have v := a.launch.2
  have g := a.launch.1
  rw [show Key.tap n=Key.tap n+2-2 by omega] at g
  have u := isolatedAt g
  rw [show Key.tap n+2-1=Key.tap n+1 by omega] at u
  have b := v.ready.control
  have r := v.switchControl.ready.control
  rw [show Key.tap n+1+6=Key.tap n+7 by omega,Int.add_sub_cancel,Bool.true_and] at b
  rw [Int.add_sub_cancel,Bool.not_true,Bool.false_and] at r
  dsimp only
  rw [u.2]
  exact ⟨u.1,b.1,rfl,v.use.mpr rfl,fun f => Bool.false_ne_true (v.switchControl.use.mp f),
    b.2.2.1,r.2.2.1⟩

theorem Route.reverse (a : Route x n p e) (m : 24≤n) :
    rings (flip (run x 7) (Key.tap n+1)) ↔ ¬rings x := by
  let y := flip (run x 7) (Key.tap n+1)
  have q : Key.Open (run y 17) n false ∧ run y 17 (Key.tap n)=hit p e (x (Key.tap n+13)) := by
    rw [show 17=1+16 by rfl,run_add,show run y 1=flip (run x 8) (Key.tap n+2)
      from a.second.2.2.1]
    simpa using a.launch.2.switchControl.result
  rw [Key.exact (beginsAt q.1 (by unfold Key.address Flare.gate;omega)) q.1,
    q.2,routeAt a m]
  simp

theorem Active.suppress (a : Active x n c h) (m : 24≤n) :
    ¬rings (flip (run x 7) (Key.tap n)) := by
  let y := flip (run x 7) (Key.tap n)
  obtain ⟨v,r,g,f⟩ := a.last
  obtain ⟨u,l,w,b,t⟩ := toggleLast g.2 r f
  have z : Last (flip (run x 8) (Key.tap n+1)) n u := ⟨g.1.alter (by unfold place;omega),w⟩
  have sol : Key.Open (run y 9) n false ∧ run y 9 (Key.tap n)=true := by
    have h0 := a.ready.control.2.2.2
    rw [Int.add_sub_cancel] at h0
    rw [show 9=1+8 by rfl,run_add,show run y 1=flip (run x 8) (Key.tap n+1) from h0,←t]
    exact z.endAt l b
  rw [Key.exact (beginsAt sol.1 (by unfold Key.address Flare.gate;omega)) sol.1,sol.2]
  decide

theorem Route.suppress (a : Route x n p e) (m : 24≤n) :
    ¬rings (flip (run x 15) (Key.tap n)) := by
  rw [show 15=8+7 by rfl,run_add]
  exact a.launch.2.suppress m

theorem Route.phase (a : Route x n p e) :
    Route (flip x (Key.tap n+2+↑(phaseSite p))) n p (!e) := by
  rw [Route,switch]
  exact ⟨a.1.alter (by unfold place;omega),change a.2 _⟩

theorem Route.raw (a : Route x n p e) :
    Route (flip x (Key.tap n+13)) n p e := by
  refine ⟨a.1.alter (by unfold place;omega),?_⟩
  intro i hi
  rw [Five.Stock.flip,if_neg (by omega),a.2 i hi]

theorem Route.input (a : Route x n p e) (m : 24≤n) :
    let j := Key.tap n
    let b := x (j+13)
    (rings (flip x (j+13)) ↔ hit p e (!b)=true) ∧
    (rings (flip x (j+2+↑(phaseSite p))) ↔ hit p (!e) b=true) := by
  have hi : phaseSite p<11 := by cases p <;> decide
  dsimp only
  rw [routeAt a.raw m,routeAt a.phase m,Five.Stock.flip,if_pos rfl,
    Five.Stock.flip,if_neg (by omega)]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
