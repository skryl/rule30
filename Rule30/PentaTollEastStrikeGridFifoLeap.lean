import Rule30.PentaTollEastStrikeGridFifoCyclicSimulation
import Rule30.PentaTollEastStrikeGridFifoOverwrite
import Rule30.TrackLyricLeap

/-! A single predetermined address at every tick, the same for the
cyclic tag receiver and for live writes. A high is accepted immediately.
The path jumps to the right of the light cone between pin visits. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Leap
open TrackLyric.Leap
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 650

theorem cyclic (p : List Bool) (t : Nat) :
    run ((Cyclic.install p).row []) t (site t)=true ↔
      ∃k,t=524288*k+69556 ∧ Cyclic.tape p k=[] := by
  have e : TrackLyric.Leap.clear ((Cyclic.install p).row []) 8 := by
    intro j l
    rw [Cyclic.east _ _ _ l]
    simp
  rw [TrackLyric.Leap.pin e]
  apply exists_congr
  intro k
  rw [(Cyclic.slot (Cyclic.runs (Cyclic.seed p []) k)).1.contact,Cyclic.vacant]

theorem listen (p : List Bool) (cut : Nat) :
    Halts CTS.next CTS.halted (CTS.initial Tag.program p) ↔
      ∃t,cut≤t ∧ t<max cut (524288*p.length)+524288 ∧
        run ((Cyclic.install p).row []) t (site t)=true := by
  rw [Cyclic.correct p []]
  constructor
  · rintro ⟨v,f⟩
    obtain ⟨k,_,h⟩ := (Cyclic.exactTimes p [] v).mp f
    let j := max p.length ((cut+454731)/524288)
    have z := ((Cyclic.empty _ _).mp h).2
    exact ⟨524288*j+69556,by unfold j;omega,by unfold j;omega,
      (cyclic _ _).mpr ⟨j,rfl,(Cyclic.empty _ _).mpr ⟨by unfold j;omega,z⟩⟩⟩
  rintro ⟨t,_,_,h⟩
  obtain ⟨k,_,z⟩ := (cyclic p t).mp h
  exact ⟨_,(Cyclic.exactTimes _ _ _).mpr ⟨k,rfl,z⟩⟩

theorem write {g : Write.Program} {n r : Nat} (p : List Bool)
    (h : Controller.Repeats g n r) (t : Nat) :
    let x := (Write.install p g n r).row []
    run x t (site t)=true ↔ ∃k,t=524288*k+69556 ∧ Write.queue p g x k=[] := by
  have e : TrackLyric.Leap.clear ((Write.install p g n r).row []) 8 := by
    intro j l
    rw [Write.east p h _ _ l]
    simp
  dsimp only
  rw [TrackLyric.Leap.pin e]
  apply exists_congr
  intro k
  rw [←run_add,(Write.registers p h [] k).2]

theorem after {g : Write.Program} {n r : Nat} (p : List Bool)
    (h : Controller.Repeats g n r) (cut : Nat) :
    let x := (Write.install p g n r).row []
    (∃t,cut≤t ∧ run x t (site t)=true) ↔ Plate.alarm.eventually x := by
  dsimp only
  constructor
  · rintro ⟨t,_,e⟩
    obtain ⟨k,_,z⟩ := (write p h t).mp e
    exact ⟨_,(Write.exactTimes p h [] _).mpr ⟨k,rfl,z⟩⟩
  rintro ⟨t,e⟩
  obtain ⟨k,_,z⟩ := (Write.exactTimes p h [] t).mp e
  exact ⟨524288*(k+cut)+69556,by omega,(write p h _).mpr ⟨_,rfl,Write.persists z cut⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Leap
