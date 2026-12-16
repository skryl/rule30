import Rule30.CopperGuardForever
import Rule30.TrackSpanAlias
import Rule30.DoubleRelayBobbinTrackQuietPatch
/-!
Explicit common-orbit start dates above any requested bound.
No large compiled word or physical orbit needs to be evaluated.
-/
namespace Rule30.Copper.GuardForever
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age)
set_option Elab.async false
set_option maxRecDepth 8192

theorem span_ge (P w : Word) : w.length≤TrackSignal.Span.stride P*age 0 (Weave.input w) := by
  exact Nat.le_trans (TrackSignal.Span.large w)
    (Nat.le_mul_of_pos_left _ (TrackSignal.Span.period P))

theorem queue_ge (p : CTS.Program) (w : Word) : w.length≤Queue.stamp p (Weave.input w) := by
  have h (v : Word) : v.length≤Queue.body v := by
    induction v with
    | nil => exact Nat.zero_le _
    | cons b y ih => rw [List.length_cons,Queue.body];omega
  have l := h (Weave.input w)
  rw [Weave.length] at l
  have e : 0<(Queue.panel p).P := (Queue.panel p).e.positive (Queue.panel p).i
  have f := Nat.le_mul_of_pos_left (Queue.body (Weave.input w)+1) e
  rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_trans (by omega) f) (Nat.le_succ _)

theorem quiet_ge (w : Word) : w.length≤Track.Quiet.age 0 (Weave.input w) := by
  have f : w.length≤Track.Quiet.number (Weave.input w) := by
    induction w with
    | nil => exact Nat.zero_le _
    | cons b w ih =>
      rw [List.length_cons,Track.Quiet.head_byte]
      split <;> omega
  rw [Track.Quiet.age,Nat.pow_zero,Nat.one_mul]
  omega

theorem fixed_span (n : Nat) : n≤TrackSignal.Span.stride Track.Fixed.P*age 0 (fixed n) :=
  Nat.le_trans (fixed_word n) (span_ge Track.Fixed.P _)

theorem twin_span (n : Nat) : n≤TrackSignal.Span.stride Track.Twin.Fixed.P*age 0 (twin n) :=
  Nat.le_trans (twin_word n) (span_ge Track.Twin.Fixed.P _)

theorem fixed_queue (n : Nat) : n≤Queue.stamp Track.Fixed.source (fixed n) :=
  Nat.le_trans (fixed_word n) (queue_ge Track.Fixed.source _)

theorem twin_queue (n : Nat) : n≤Queue.stamp Track.Twin.Fixed.program (twin n) :=
  Nat.le_trans (twin_word n) (queue_ge Track.Twin.Fixed.program _)

theorem fixed_quiet (n : Nat) : n≤Track.Quiet.age 0 (fixed n) :=
  Nat.le_trans (fixed_word n) (quiet_ge _)

theorem twin_quiet (n : Nat) : n≤Track.Quiet.age 0 (twin n) :=
  Nat.le_trans (twin_word n) (quiet_ge _)

end Rule30.Copper.GuardForever
