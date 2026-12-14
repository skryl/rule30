import Rule30.CompassPilotCycle

/-!
For this pilot, the mark is ever reached exactly when it appears
in one of the first three passes. This classification uses the
specific three appendants of Plan.pilot.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Plan (pilot erase)
open Pulse (Word)
open CTS (initial next)

def accepts (z : Summary) : Prop :=
  detects z ∨ detects (go z) ∨ detects (go (go z))

theorem rotation (z : Summary) : accepts (go z) ↔ accepts z := by
  unfold accepts
  rw [cycle]
  simp only [or_assoc,or_left_comm,or_comm]

theorem before (x : pilot.Frame) (t : Nat)
    (h : pilot.reports (iterateSource pilot.advance x t)) : accepts (picture x) := by
  induction t generalizing x with
  | zero => exact .inl ((report _).mp h)
  | succ t ih =>
    by_cases v : pilot.reports x
    · exact .inl ((report _).mp v)
    have g := ih (pilot.advance x) h
    rwa [map x v,rotation] at g

theorem early (x : pilot.Frame) (h : accepts (picture x)) :
    ∃ t<3, pilot.reports (iterateSource pilot.advance x t) := by
  by_cases u : pilot.reports x
  · exact ⟨0,by decide,u⟩
  by_cases v : pilot.reports (pilot.advance x)
  · exact ⟨1,by decide,v⟩
  refine ⟨2,by decide,?_⟩
  change pilot.reports (pilot.advance (pilot.advance x))
  rw [report,map _ v,map _ u]
  have a := (not_congr (report _)).mp u
  have b := (not_congr (report _)).mp v
  rw [map _ u] at b
  exact (h.resolve_left a).resolve_left b

theorem classified (x : pilot.Frame) :
    Halts pilot.advance pilot.reports x ↔ accepts (picture x) := by
  constructor
  · rintro ⟨t,h⟩
    exact before x _ h
  intro a
  obtain ⟨t,_,g⟩ := early x a
  exact ⟨t,g⟩

def marked (w : Word) := Halts next pilot.marked (initial pilot.prog w)

theorem pilotMark (w : Word) : marked w ↔ accepts (describe 0 w) := by
  rw [marked,←pilot.source_start,pilot.reach_iff,classified,picture,Plan.Target.start]
  simp only [Plan.erase_pack]
  rfl

theorem three (w : Word) :
    marked w ↔ ∃ t<3, pilot.reports (iterateSource pilot.advance (pilot.start w) t) := by
  rw [marked,←pilot.source_start,pilot.reach_iff]
  constructor
  · exact fun a => early _ ((classified _).mp a)
  rintro ⟨t,_,h⟩
  exact ⟨t,h⟩

end Rule30.Rotor.Front.Pair.Compass.Pilot
