import Rule30.TrackVoltageRing

namespace Rule30.TrackSignal.Beacon
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)

/-! On compiled inputs one test gives exactly two warnings,
thirty and ten commands before first exhaustion. -/
open Queue.Flare.Focus.Path (live)

variable {P w : Word} (a : Approaches P w) (h : 0<P.length)

theorem prior {n j : Nat} (t : Ends (boundary P w) n) (l : j<n) :
    live (table P) (Weave.input w) j :=
  fun i hi g => Nat.not_le_of_lt (Nat.lt_trans hi l) ((t i).mp g)

include a h

theorem two (j : Nat) :
    Observed P ((Span.code P).row (Weave.input w)) j ↔
      Ends (boundary P w) (j+30) ∨ Ends (boundary P w) (j+10) := by
  rw [observed,Track.Timing.pair]
  constructor
  · rintro ⟨_,p|q⟩
    · exact .inr ((a.ten h _).mp p)
    exact .inl ((a.thirty h _).mp q)
  rintro (r|r)
  · exact ⟨prior r (by omega),.inr ((a.thirty h j).mpr r)⟩
  exact ⟨prior r (by omega),.inl ((a.ten h j).mpr r)⟩

def Twice (P : Word) (x : Row) := ∃k,∀j, Observed P x j ↔ j=k ∨ j=k+20

theorem twice :
    Twice P ((Span.code P).row (Weave.input w)) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨k,l⟩
    rcases (two a h k).mp ((l k).mpr (.inl rfl)) with e|e <;> exact e.terminal
  intro z
  obtain ⟨k,e⟩ := (a z).warning h
  have r := (a.thirty h k).mp e
  refine ⟨k,fun j => ?_⟩
  rw [two a h]
  constructor
  · rintro (l|l)
    · exact .inl (by have := r.unique l;omega)
    exact .inr (by have := r.unique l;omega)
  rintro (rfl|rfl)
  · exact .inl r
  exact .inr r

end Rule30.TrackSignal.Beacon
