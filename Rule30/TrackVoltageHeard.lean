import Rule30.TrackVoltageMeasure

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

/-! All visits and warnings using the direct head cell. -/

open Span (picture)

variable (P w : Word)

theorem walk (j : Nat) (y : Row) :
    Run P (picture P w 0) j y ↔ Span.Walk P (picture P w 0) j y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [Run,Span.Walk]
    constructor <;> rintro ⟨z,d,l,a,rfl⟩
    · have v := (ih z).mp l
      obtain ⟨_,rfl⟩ := (Span.path P w j _).mp v
      exact ⟨_,d,v,(measure P w j _).mp a,rfl⟩
    obtain ⟨_,rfl⟩ := (Span.path P w j _).mp l
    exact ⟨_,d,(ih _).mpr l,(measure P w j _).mpr a,rfl⟩

theorem heard (j : Nat) :
    Hit P ((Span.code P).row (Weave.input w)) j ↔
      Observed P ((Span.code P).row (Weave.input w)) j := by
  rw [Span.encoded]
  change Hit P (picture P w 0) j ↔ Observed P (picture P w 0) j
  constructor <;> rintro ⟨y,l,a⟩
  · have v := (walk P w j y).mp l
    obtain ⟨_,rfl⟩ := (Span.path P w j _).mp v
    exact ⟨_,v,(ring P w j).mp a⟩
  obtain ⟨_,rfl⟩ := (Span.path P w j _).mp l
  exact ⟨_,(walk P w j _).mpr l,(ring P w j).mpr a⟩

def Sends (x : Row) := ∃ j, Hit P x j

theorem correct (a : Approaches P w) (h : 0<P.length) :
    Sends P ((Span.code P).row (Weave.input w)) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨j,e⟩
    rw [heard,two a h] at e
    rcases e with g|g <;> exact g.terminal
  intro e
  obtain ⟨k,g⟩ := (twice a h).mpr e
  exact ⟨k,(heard P w k).mpr ((g k).mpr (.inl rfl))⟩

end Rule30.TrackSignal.Beacon
