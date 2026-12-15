import Rule30.CompassBellCrestTempoFieldCarryChimeGrowth

/-! After all input bits have passed, either the very same sensor
keeps reporting a newly generated command every 447663 ticks
or it remains silent forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Recur.Tag (reports)

def finish (k : Nat) := period*k+40519

theorem completes (w : Word) (t : Nat) :
    reports (seed w) t ↔ ∃k,t=finish k ∧ mark (seed w) k=true := by
  constructor
  · rintro ⟨u,g,rfl⟩
    obtain ⟨i,rfl,p⟩ := (loaded w).1.report.mp g
    exact ⟨i+1,by unfold finish Recur.anchor period;omega,p⟩
  rintro ⟨k,rfl,p⟩
  cases k with
  | zero => rw [seed,answer,Recur.state] at p;contradiction
  | succ k =>
    exact ⟨Recur.anchor k+45,(loaded w).1.report.mpr ⟨k,rfl,p⟩,
      by unfold finish Recur.anchor period;omega⟩

theorem suffix (w : Word) (t : Nat) (l : finish w.length≤t) :
    reports (seed w) t ↔ root w=true ∧ ∃n,t=finish w.length+447663*n := by
  rw [completes]
  constructor
  · rintro ⟨k,rfl,h⟩
    obtain ⟨g,n,rfl⟩ := (rawTests _ _ (by unfold finish period at l;omega)).mp h
    exact ⟨g,n,by unfold finish visit period;omega⟩
  rintro ⟨g,n,rfl⟩
  exact ⟨visit w n,by unfold finish visit period;omega,
    (rawTests _ _ (by unfold visit;omega)).mpr ⟨g,n,rfl⟩⟩

theorem tests (w : Word) (n : Nat) :
    reports (seed w) (finish w.length+447663*n) ↔
      target.marked (go (start w) (date w w.length+64*n+1)) := by
  rw [recurring,suffix _ _ (by omega)]
  exact and_iff_left ⟨n,rfl⟩

theorem unlimited (w : Word) :
    (∀i,∃t,i≤t ∧ reports (seed w) t) ↔ root w=true := by
  constructor
  · intro h
    obtain ⟨t,l,g⟩ := h (finish w.length)
    exact ((suffix w t l).mp g).1
  intro h i
  exact ⟨_,by omega,(tests _ i).mpr ((recurring w i).mpr h)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
