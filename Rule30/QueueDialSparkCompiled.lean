import Rule30.QueueDialSparkWindow

/-! A prefix with any admissible even number of switches in front of a compiled two-counter program. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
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
open Ruler.Logic (delta step_delta)
open Flare.Copy (flip)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Compiled
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "guard" => Portal.Compiled.guard
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))


private theorem big (P : Word) (m h j n : Nat) (v : Word) (i : Nat) :
    2≤Portal.rank P m h j n v i+1 := by have := Portal.large P m h j n v i;omega

private theorem room (P : Word) (m h j n : Nat) (v : Word) (i : Nat) :
    2*n+2≤Portal.rank P m h j n v i := by
  unfold Portal.rank Portal.base Portal.amount Portal.size
  rw [Nat.succ_mul (2*m) n]
  omega

def device (h : Nat) (w : Word) : Device := ⟨guard p s h w,big ..⟩
def row (h : Nat) (w : Word) := (code (device p s h)).row w
def alarm (h : Nat) (w : Word) := Welcome.seen (row p s h w)

variable {h : Nat} {w : Word}

theorem installed (h : Nat) (w : Word) : row p s h w=(device p s h w).seed :=
  encoded _ _

theorem valid (g : fits (half p) h w.length) (z : w.length%2=0) :
    (device p s h w).active := ⟨Portal.Compiled.valid p s g z,room ..⟩

theorem verdict (g : fits (half p) h w.length) (z : w.length%2=0) :
    alarm p s h w ↔ vote w=true := by
  rw [alarm,installed]
  exact ((device p s h w).gate (valid p s g z)).1

theorem choice (g : fits (half p) h w.length) (z : w.length%2=0) :
    Weave.Stops (machine (pay p)).compile (false,(device p s h w).W) ↔
      alarm p s h w ∨ Halts (Two.step p) (Two.stopped p) s := by
  rw [verdict p s g z,←Portal.Compiled.reports p s g z]
  exact Portal.Compiled.choice p s g z

theorem sound (g : fits (half p) h w.length) (z : w.length%2=0)
    (d : alarm p s h w) :
    Weave.Stops (machine (pay p)).compile (false,(device p s h w).W) :=
  (choice p s g z).mpr (Or.inl d)

theorem missed (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) :
    Weave.Stops (machine (pay p)).compile (false,(device p s h w).W) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (choice p s g z).trans (or_iff_right q)

end Compiled
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
