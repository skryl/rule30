import Rule30.QueueDialTempoRoute

/-! A single physical test on a generated live head. All four cases use exact command dates in the same retimed execution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Duplex (Good P block rank)

def encode := QueueVeto.FuseTrack.code board
def row (w : Word) := encode.row w
def hears (w : Word) := ∃t,QueueVeto.FuseLine.pulse (row w) 0 t
def due (w : Word) := QueueVeto.FuseTrack.date (board w).ticks
def edited (w : Word) := QueueVeto.FuseTrack.altered (row w) (board w).ticks

variable {m : Nat} {a b : Bool} {w : Word}

theorem installed (w : Word) : row w=(board w).seed := QueueVeto.FuseTrack.encoded _ _

theorem yes (g : Good m a (!a) w) :
    QueueVeto.FuseLine.First (row w) 0 (due w) ∧
    Track.Ends (Track.boundary Duplex.P w) (Duplex.rank w+10) ∧
    ∀t,¬Duplex.trip (edited w) t := by
  have y : voltage w=true := by rw [value g];cases a <;> rfl
  rw [edited,installed]
  exact ⟨(QueueVeto.FuseTrack.report (ready g) y).1,
    Duplex.ending g,Duplex.reset (ready g) y⟩

theorem no (g : Good m a a w) :
    (∀t,¬QueueVeto.FuseLine.pulse (row w) 0 t) ∧
    ¬Weave.Stops (machine Duplex.P).compile (false,w) ∧
    Duplex.trip (edited w) (due w) ∧ ∀t<due w,¬Duplex.trip (edited w) t := by
  have y : voltage w=false := by rw [value g,Bool.xor_self]
  rw [edited,installed]
  exact ⟨QueueVeto.FuseTrack.silent (ready g) y,Duplex.repeats g,Duplex.set (ready g) y⟩

theorem physical (g : Good m a b w) : hears w ↔ a≠b := by
  by_cases e : a=b
  · subst b
    exact iff_of_false (fun ⟨t,f⟩ => (no g).1 t f) (by simp)
  have d : b=(!a) := Bool.eq_not_of_ne (Ne.symm e)
  subst b
  exact iff_of_true ⟨_,(yes g).1.1⟩ e

theorem exact (g : Good m a b w) : hears w ↔ Weave.Stops (machine Duplex.P).compile (false,w) :=
  (physical g).trans (Duplex.stops g).symm

theorem unbounded (n : Nat) (a b : Bool) :
    let w := Duplex.source n a b
    n≤Duplex.rank w ∧ (input w).length<Duplex.rank w ∧
    (hears w ↔ Weave.Stops (machine Duplex.P).compile (false,w)) ∧ (hears w ↔ a≠b) := by
  intro w
  have g : Good n a b w := Duplex.concrete n a b
  have z := g.1
  have y := Nat.lt_two_pow_self (n:=n)
  exact ⟨by unfold Duplex.rank;omega,by rw [Weave.length,Duplex.rank];omega,exact g,physical g⟩


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
