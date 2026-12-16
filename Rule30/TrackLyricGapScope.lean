import Rule30.TrackLyricGap
import Rule30.TrackLyricBurstScope
import Rule30.TrackLyricLift

/-! The positive experiment has a finite replay hypothesis.
A false classification followed by
a million genuine pulses still has exactly the same pulse times as the
true positive. -/
namespace Rule30.TrackLyric.Gap
open Penta.Toll.East.StrikeGrid
open HiddenTile.Ivy.Fifo (Word line)
open Burst (trip)
open Burst.Scope (target result patch)
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 1000

def row (a b c d e : Bool) := install.row (patch a b c d e)

def Replay := ∀a b c d e,trip (row a b c d e)=result a b c d e

theorem sixteen (h : Replay) (a c d e : Bool) (cut : Nat) :
    (∃t,cut≤t ∧ t<cut+524288 ∧ report (row a false c d e) t) ↔ target a false c d e := by
  refine (late (patch a false c d e) cut).trans ?_
  have ht := h a false c d e
  change trip (row a false c d e)=true ↔ _
  rw [ht,Burst.Scope.source]
  cases a <;> cases c <;> cases d <;> cases e <;> decide

def train (x : Row) := fun t => beat x t

theorem traceEq {u v : Word} (e : trip (install.row u)=trip (install.row v)) :
    train (install.row u)=train (install.row v) := by
  funext t
  apply propext
  rw [train,train,beat,beat,output,output,e]

theorem running (h : Replay) (t : Nat) :
    beat (row true true true false true) t ↔ ∃k,t=524288*k+70515 := by
  have a : trip (row true true true false true)=true := h true true true false true
  refine (output (patch true true true false true) t).trans ?_
  apply exists_congr
  exact fun _ => and_iff_left (.inr a)

/-- The complete binary pulse streams are equal. This includes the
pilot and every event after it, independently of any listener. -/
theorem indistinguishable (h : Replay) :
    (∀k,23≤(line Cycle.program (Burst.Scope.input true true true false true) k).length) ∧
    (∀k,(line Cycle.program (Burst.Scope.input false false false false false) (200+40*k)).length=8) ∧
    train (row true true true false true)=train (row false false false false false) := by
  refine ⟨Cycle.never true true false true,fun k => ?_,traceEq ?_⟩
  · exact Lift.positive 0 k
  exact (h true true true false true).trans (h false false false false false).symm

/-- If independent coins are available to a listener, its output for
every fixed coin sequence is still equal on these two experiments. -/
theorem coins (h : Replay) {α β : Type} (reader : (Nat → Prop) → α → β) (r : α) :
    reader (train (row true true true false true)) r=
      reader (train (row false false false false false)) r := by
  rw [(indistinguishable h).2.2]

end Rule30.TrackLyric.Gap
