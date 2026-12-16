import Rule30.QueueDialPortalReport

/-! Every compiled two-counter continuation supplies a high at a computable slot. No run of the continuation enters the installer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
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
open ForwardLoom.B67.Parity (pair leaves tile stride)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "encode" => ForwardLoom.B67.Parity.code
local notation "zeros" => Track.Z


namespace Compiled
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

theorem found {w : Word} (h : true∈w) : w[w.idxOf true]?=some true := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases b
    · rw [List.idxOf_cons,show (bif false == true then 0 else w.idxOf true + 1)=w.idxOf true+1 from rfl,List.getElem?_cons_succ]
      exact ih (by simpa using h)
    simp

theorem marker : true∈core p s := by
  rw [ForwardLoom.B67.Parity.raw,Track.Alphabet.tape]
  apply List.mem_flatMap.mpr
  refine ⟨.last,by simp,?_⟩
  simp [Track.Alphabet.block,Track.frame]

def slot := (core p s).idxOf true
def guard (h : Nat) (w : Word) :=
  test (pay p) (half p) h (half p) w (core p s) (slot p s)

def code (h : Nat) := QueueVeto.FuseTrack.code (fun w => (guard p s h w).board)
def row (h : Nat) (w : Word) := (code p s h).row w
def alarm (h : Nat) (w : Word) := ∃t,QueueVeto.FuseLine.pulse (row p s h w) 0 t

variable {h : Nat} {w : Word}

theorem installed (h : Nat) (w : Word) :
    row p s h w=(guard p s h w).board.seed := QueueVeto.FuseTrack.encoded _ _

theorem valid (g : fits (half p) h w.length) (z : w.length%2=0) :
    (guard p s h w).Valid :=
  usable (ForwardLoom.B67.Parity.center p) g z (found (marker p s))

theorem reports (g : fits (half p) h w.length) (z : w.length%2=0) :
    alarm p s h w ↔ vote w=true := by
  rw [alarm,installed]
  exact Test.physical _ (valid p s g z)

theorem choice (g : fits (half p) h w.length) (z : w.length%2=0) :
    let a := guard p s h w
    Weave.Stops (machine (pay p)).compile (false,a.W) ↔
      alarm p s h w ∨ Halts (Two.step p) (Two.stopped p) s := by
  have e := outcome (ForwardLoom.B67.Parity.center p) g z (core p s)
  rw [ForwardLoom.B67.Parity.target,Track.Binary.compiled,←reports p s g z] at e
  exact e

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
