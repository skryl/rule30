import Rule30.QueueDialParityLiteral

/-! Cell zero detects exactly the halting executions of a family depending essentially on every one of arbitrarily many independent letters. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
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
local notation "payload" => Duplex.P
local notation "image" => Track.emit payload


def encode := QueueVeto.FuseTrack.code board
def row (x : Word) := encode.row x
def hears (x : Word) := ∃t,QueueVeto.FuseLine.pulse (row x) 0 t
def due (x : Word) := QueueVeto.FuseTrack.date (board x).ticks
def edited (x : Word) := QueueVeto.FuseTrack.altered (row x) (board x).ticks

variable {n : Nat} {x : Word}

theorem installed (x : Word) : row x=(board x).seed := QueueVeto.FuseTrack.encoded _ _

theorem yes (h : Fits n x) (p : odd x=true) :
    QueueVeto.FuseLine.First (row x) 0 (due x) ∧
    Track.Ends (Track.boundary payload (source x)) (rank x+10) ∧
    ∀t,¬Duplex.trip (edited x) t := by
  have y := (value h).trans p
  rw [edited,installed]
  exact ⟨(QueueVeto.FuseTrack.report (ready h) y).1,(ending h p).2,Duplex.reset (ready h) y⟩

theorem no (h : Fits n x) (p : odd x=false) :
    (∀t,¬QueueVeto.FuseLine.pulse (row x) 0 t) ∧
    ¬Weave.Stops (machine payload).compile (false,source x) ∧
    Duplex.trip (edited x) (due x) ∧ ∀t<due x,¬Duplex.trip (edited x) t := by
  have y := (value h).trans p
  rw [edited,installed]
  exact ⟨QueueVeto.FuseTrack.silent (ready h) y,mt (stops h).mp (by rw [p];decide),Duplex.set (ready h) y⟩

theorem physical (h : Fits n x) : hears x ↔ odd x=true := by
  cases e : odd x
  · exact iff_of_false (fun ⟨t,f⟩ => (no h e).1 t f) (by decide)
  exact iff_of_true ⟨_,(yes h e).1.1⟩ rfl

theorem exact (h : Fits n x) : hears x ↔ Weave.Stops (machine payload).compile (false,source x) :=
  (physical h).trans (stops h).symm

theorem essential (u v : Word) (e : u.length+v.length+1=2^(n+1)) :
    hears (u++true::v) ↔ ¬hears (u++false::v) := by
  have h (b : Bool) : Fits n (u++b::v) := by simp [Fits];omega
  rw [physical (h true),physical (h false)]
  simp [odd,weight,Track.Timing.ones,List.filter_append,List.filter_cons]
  omega

theorem additive (u v : Word) :
    scale (u++true::v)=scale (u++false::v)+2 := by
  simp [scale,rank,weight,Track.Timing.ones,List.filter_append,List.filter_cons]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
