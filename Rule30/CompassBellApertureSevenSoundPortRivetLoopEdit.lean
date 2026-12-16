import Rule30.CompassBellApertureSevenSoundPortRivetLoopClock

/-! An incoming difference can be vetoed by changing its leading
cell at any earlier time. The complete eastern half-line then
agrees through delivery and the independent pulse carries a high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop

def veto (x : Row) (j u : Nat) := Sentry.flip (run x u) (pin j+↑u)
variable {x y : Row} {j t u : Nat}

theorem one (x : Row) (j u : Nat) :
    veto x j u (pin j+↑u)= !run x u (pin j+↑u) ∧
    ∀i,i≠pin j+↑u → veto x j u i=run x u i := by
  refine ⟨by simp [veto,Sentry.flip,Tower.trial],?_⟩
  intro i h
  rw [veto,Sentry.flip,Tower.trial,if_neg h]

theorem removed (a : Rightmost x y (pin j)) (u : Nat) :
    Same (veto x j u) (run y u) (pin j+↑u-1) := by
  intro i l
  have r := a.after u
  by_cases g : i=pin j+↑u
  · rw [g,(one _ _ _).1]
    exact (show ∀b c : Bool,b≠c → (!b)=c by decide) _ _ r.1
  rw [(one _ _ _).2 _ g,r.2 _ (by omega)]

theorem restored (a : Rightmost x y (pin j)) (l : u+t≤date j) :
    ∀i≥0,run (veto x j u) t i=run y (u+t) i := by
  intro i b
  rw [run_add]
  exact ((removed a u).after t) _ (by unfold pin;omega)

theorem returnMark (s : Stage y high) (j : Nat) :
    run y (date j) 1=true ∧ run y (date j) 2=false ∧ run y (date j) 3=true := by
  have a : Stage (run y (26*j)) high := stageAt s (living j)
  obtain ⟨z,g,e⟩ := (around a (t:=25) (by decide)).2
  have f : ∀w∈levels true 25,w.testBit 0=true ∧ w.testBit 1=false ∧
      w.testBit 2=true := by decide +kernel
  rw [date,run_add]
  obtain ⟨i,b,c⟩ := f _ g
  exact ⟨(e 0 (by decide)).symm.trans i,(e 1 (by decide)).symm.trans b,
    (e 2 (by decide)).symm.trans c⟩

theorem recover (s : Stage y high) (a : Rightmost x y (pin j)) (l : u<date j) :
    let z := veto x j u
    (∀t≤date j-u,¬alarm.fires (run z t)) ∧
    marker (run z (date j-u))=true ∧ sound (run z (date j-u))=true := by
  dsimp only
  constructor
  · intro t b
    have r := restored a (u:=u) (t:=t) (by omega)
    rw [alarm_iff,r 0 (by decide),r 1 (by decide),r 2 (by decide),←alarm_iff]
    exact noAlarm s _
  have r := restored a (u:=u) (t:=date j-u) (by omega)
  rw [show u+(date j-u)=date j by omega] at r
  obtain ⟨i,b,c⟩ := returnMark s j
  have g := endFace s j
  rw [Prod.mk.injEq] at g
  have yes : marker (run (veto x j u) (date j-u))=true := by
    rw [marker,r 1 (by decide),r 2 (by decide),r 3 (by decide),i,b,c]
    rfl
  exact ⟨yes,by rw [sound,yes,r 0 (by decide),g.1];rfl⟩

theorem pinControl (s : Stage y high) (a : Rightmost x y (pin j)) :
    let z := run x (26*j+24)
    z 1=true ∧ Rule30.step z 0=false ∧
      Rule30.step (Sentry.flip z 1) 0=true ∧ ¬alarm.fires (Rule30.step (Sentry.flip z 1)) := by
  have f := contact s a (Nat.le_refl j)
  rw [decide_eq_false (Nat.lt_irrefl j)] at f
  dsimp only
  refine ⟨f.east,(breakAt s a).low,?_⟩
  have v : Rule30.step (Sentry.flip (run x (26*j+24)) 1) 0=true := by
    change localRule (Sentry.flip _ 1 (-1)) (Sentry.flip _ 1 0) (Sentry.flip _ 1 1)=true
    simp [Sentry.flip,Tower.trial,f.west,f.center,f.east,localRule]
  exact ⟨v,by rw [alarm_iff,v];simp⟩

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
