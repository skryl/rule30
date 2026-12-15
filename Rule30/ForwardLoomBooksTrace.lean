import Rule30.ForwardLoomBooksLive

/-! All syntactic records use the same positive-duration simulation
as the one-record case. The contact time is fixed for each pair. -/
namespace Rule30.SparseTag.Books
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Scale (detector)
open Record (Trace simulation)

variable (xs : Line) (b : Bool)

theorem trace (f : Line → Nat) (a : detector.eventually ((code f).row (raw xs b)) ↔
    Reaches (CTS.initial program (raw xs b))) : Trace (raw xs b) (clock xs (f xs) b) := by
  rw [encoded] at a
  refine ⟨loaded ..,rfl,rfl,steady _ _,?_,a⟩
  intro t l
  rw [length] at l
  apply (contact xs (f xs) b).2.2.2
  have g : Duel.budget (size xs)≤(station xs (f xs)).reserve := Nat.le_max_left _ _
  omega

theorem initialized :
    simulation.Rel (CTS.initial program (raw xs b)) ((code age).row (raw xs b)) := by
  rw [encoded,←(contact xs (age xs) b).1]
  exact (trace xs b age (detects xs b)).initial

theorem observed (i : Nat) :
    let c := clock xs (age xs) b
    Record.stamp (raw xs b) i=c.P*Focus.Path.elapsed program (raw xs b) i :=
  (trace xs b age (detects xs b)).time _

end Rule30.SparseTag.Books
