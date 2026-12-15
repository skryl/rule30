import Rule30.WatchHeadCanalSplitHead

/-! A single-valued positive-duration simulation of the Split
family. Source schedules certify the correspondence. The local
alarm and the two input sites never consult them. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Split
open Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split

def simulation : Simulation (@CTS.next model.prog) model.marked Watched.alarm where
  Rel s x := ∃ (a : Input) (j : Nat), a.Ready j ∧ s=a.atStep j ∧ x=scene a j
  finish := by
    rintro _ _ ⟨a,j,p,rfl,rfl⟩ m
    exact ⟨0,(immediate p).mpr m⟩
  advance := by
    rintro _ _ ⟨a,j,p,rfl,rfl⟩ m
    have h : sample a j < sample a (j+1) := strict a (Nat.lt_succ_self j)
    refine ⟨sample a (j+1)-sample a j,by omega,⟨a,j+1,p.next m,?_,?_⟩,?_⟩
    · exact (Bell.Crest.Scan.Split.advance _ _).symm
    · rw [scene,scene,←run_add,Nat.add_sub_of_le (Nat.le_of_lt h)]
    intro t l
    rw [scene,←run_add]
    exact prior (p.next m) _ (by omega)


theorem initialized (a : Input) :
    simulation.Rel (CTS.initial model.prog a.seed) (code.row a.seed) := by
  rw [position]
  exact ⟨a,0,fun _ l => by omega,rfl,rfl⟩

theorem exact (a : Input) :
    Watched.alarm.eventually (code.row a.seed) ↔ Bell.Crest.Scan.Split.accepts a.seed :=
  (simulation.correct (initialized a)).symm

theorem irregular : ¬Ring.Peak.Color.regular
    (fun w => Watched.alarm.eventually (code.row w)) := nonregular exact

variable {s r : CTS.Config model.prog} {x : Row}

theorem uniqueState (p : simulation.Rel s x) (q : simulation.Rel r x) : s=r := by
  obtain ⟨a,i,f,rfl,rfl⟩ := p
  obtain ⟨b,j,g,rfl,e⟩ := q
  obtain ⟨rfl,rfl⟩ := identifies f g e
  rfl

theorem head (p : simulation.Rel s x) (q : s.phase=model.mark) :
    s.tape.head?=some (x 1) := by
  obtain ⟨a,j,f,rfl,rfl⟩ := p
  rw [transfer f (actual f q)]
  exact carries f q

theorem instant (p : simulation.Rel s x) : Watched.alarm.fires x ↔ model.marked s := by
  obtain ⟨a,j,f,rfl,rfl⟩ := p
  exact immediate f

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Split
