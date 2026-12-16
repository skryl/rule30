import Rule30.TrackWestSignal

namespace Rule30.TrackSignal.West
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
open Span (clock stride picture)

/-! A west-neighbor measurement on every compiled input.
One can select any echo, with no upper bound. -/

theorem positive {P w : Word} {j : Nat}
    (g : Beacon.Observed P ((Span.code P).row (Weave.input w)) j) : 0<j := by
  have h := (Beacon.observed P w j).mp g |>.2
  cases j with
  | zero =>
    have e : (Weave.input w).length=10 := congrArg List.length h
    rw [Weave.length] at e
    omega
  | succ j => omega

def Report (P : Word) (x : Row) (k : Nat) := ∃j,Heard P x j k 0

theorem correct {P w : Word} (a : Approaches P w) (h : 0<P.length) (k : Nat) :
    Report P ((Span.code P).row (Weave.input w)) k ↔
      Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨j,e⟩
    have g := ((heard P w j k 0).mp e).2
    rcases (Beacon.two a h j).mp g with r|r <;> exact r.terminal
  intro u
  obtain ⟨j,b⟩ := (Beacon.twice a h).mpr u
  have o := (b j).mpr (.inl rfl)
  exact ⟨j,(heard P w j k 0).mpr ⟨positive o,o⟩⟩

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (k : Nat)

theorem fixed :
    Report Track.Fixed.P ((Span.code Track.Fixed.P).row (Track.Fixed.input p s)) k ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct (Track.Fixed.approaches p s) (List.length_pos_iff.mpr Track.Fixed.nonempty) k).trans
    (Track.Fixed.correct p s)

theorem twin :
    Report Track.Twin.Fixed.P ((Span.code Track.Twin.Fixed.P).row (Track.Twin.Fixed.seed p s)) k ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct (Track.Twin.approaches Universal.program (Universal.initial p s))
    (List.length_pos_iff.mpr Track.Twin.Fixed.nonempty) k).trans (Track.Twin.Fixed.correct p s)

theorem script :
    Report Script.payload ((Span.code Script.payload).row (Script.input p s)) k ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct (Beacon.scriptApproaches p s) (Script.alphabet.program_pos _) k).trans (Script.fixed p s)

end Rule30.TrackSignal.West
