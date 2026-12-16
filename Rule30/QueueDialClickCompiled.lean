import Rule30.QueueDialClickSame

/-! Any compiled program and configuration with two independent leading switches and an arbitrary paired data word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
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
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open Center.Reverse (word)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Compiled
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

open Herald (blocks labels)
variable {h : Nat} {x y : Word} {b c r t : Bool}

def ballot (b c : Bool) (x : Word) := b::c::blocks x
def device (h : Nat) (b c : Bool) (x : Word) : Device :=
  ⟨guard p s h (ballot b c x),b,c,(guard p s h (ballot false false x)).W⟩
def row (h : Nat) (b c : Bool) (x : Word) := (code (device p s h b c)).row x
def alarm (h : Nat) (b c : Bool) (x : Word) := Welcome.seen (row p s h b c x)
def width (x : Word) := 2+4*x.length

theorem installed (h : Nat) (b c : Bool) (x : Word) :
    row p s h b c x=(device p s h b c x).seed := encoded _ _

theorem length (b c : Bool) (x : Word) : (ballot b c x).length=width x := by
  rw [ballot,List.length_cons,List.length_cons,Herald.size,width];omega

theorem room (b c : Bool) (g : fits (half p) h (width x)) :
    fits (half p) h (ballot b c x).length := by rw [length];exact g

theorem even (b c : Bool) (x : Word) : (ballot b c x).length%2=0 := by
  rw [length,width];omega

theorem voteEq (b c : Bool) (x : Word) : vote (ballot b c x)=(b ^^ c) := by
  rw [show ballot b c x=labels [b,c] x from rfl,Herald.ballot]
  cases b <;> cases c <;> rfl

private theorem big (P v : Word) (m h j n i : Nat) :
    14≤Portal.rank P m h j n v i := by
  unfold Portal.rank Portal.base Portal.amount;omega

theorem valid (b c : Bool) (g : fits (half p) h (width x)) :
    (device p s h b c x).active :=
  ⟨big ..,Portal.Compiled.valid p s (room p b c g) (even ..),voteEq b c x⟩

theorem verdict (b c : Bool) (g : fits (half p) h (width x)) :
    alarm p s h b c x ↔ (b ^^ c)=true := by
  rw [alarm,installed]
  exact ((device p s h b c x).gate (valid p s b c g)).1

theorem choice (b c : Bool) (g : fits (half p) h (width x)) :
    Weave.Stops (machine (pay p)).compile (false,(device p s h b c x).W) ↔
      alarm p s h b c x ∨ Halts (Two.step p) (Two.stopped p) s := by
  rw [verdict p s b c g,←voteEq b c x,←Portal.Compiled.reports p s (room p b c g) (even ..)]
  exact Portal.Compiled.choice p s (room p b c g) (even ..)

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
