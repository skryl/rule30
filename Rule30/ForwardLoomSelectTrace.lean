import Rule30.ForwardLoomSelectResult

/-! The same orbit provides the program table, all current
Queue launches and the later stationary detector. -/
namespace Rule30.SparseTag.Select
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent)
open ForwardLoom.Scale (detector)
open Focus.Path (state elapsed)


variable (d : Nat) (xs : Line) (b : Bool)

theorem steady (i : Nat) (a : Couple.Path target (raw d xs b) i) :
    ¬CTS.halted (state program (raw d xs b) i) := by
  by_cases h : charge xs b≠0
  · obtain ⟨j,e⟩ := (source ..).mpr h
    intro f
    by_cases l : j<i
    · exact (a _ l).2 e
    rw [show j=i+(j-i) by omega,Focus.Path.plus] at e
    exact silent (p:=target) f _ e
  exact perpetual d xs b (Classical.byContradiction h) i

theorem trace : Record.Trace (raw d xs b) (clock d xs b) := by
  have h := detects d xs b
  rw [encoded] at h
  refine ⟨loaded ..,rfl,rfl,steady _ _ _,?_,h⟩
  intro t l
  rw [length] at l
  exact (actual d xs b).2.2.2 _ (by omega)

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw d xs b)) (code.row (raw d xs b)) := by
  rw [encoded,←(actual d xs b).1]
  exact (trace d xs b).initial

theorem onTime :
    Record.stamp (raw d xs true) (index d xs)=(station d xs).ticks := by
  rw [(trace d xs true).time,←ageEq]
  rfl

end Rule30.SparseTag.Select
