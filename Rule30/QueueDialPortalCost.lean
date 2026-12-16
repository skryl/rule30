import Rule30.QueueDialPortalFork

/-! The launch index uses only dimensions of the prefix, the fixed tile and the chosen continuation slot. -/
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


def size (m e n : Nat) (v : Word) := (2*m+1)*n+2*v.length+2*e
def amount (P : Word) (m e n : Nat) (v : Word) :=
  20*(2*size m e n v+1)+20*(size m e n v+1)+8*(P.length-1)*(n+Parity.weight (pair v))
def prepared (m h j n : Nat) (v : Word) :=
  tile (stride h) m (ForwardLoom.B67.Parity.left m h j n) v
def base (P : Word) (m h j n : Nat) (v : Word) :=
  amount P m (ForwardLoom.B67.Parity.right m h n) n (prepared m h j n v)
def rank (P : Word) (m h j n : Nat) (v : Word) (i : Nat) :=
  base P m h j n v+8*(stride h*i+stride h/2)

theorem dimensionFirst (m e : Nat) (w v : Word) :
    (inside m e w v).length=size m e w.length v := by
  simp only [inside,List.length_append,ForwardLoom.B67.Parity.pair_length,Track.Z_length,size]
  have := lengths m w;omega

theorem levels (m e : Nat) (w v : Word) :
    Track.Timing.ones (inside m e w v++[false])=w.length+Parity.weight (pair v) := by
  have y := weights m w
  simp [Parity.weight,inside,Track.Timing.ones,List.filter_append,Track.Z,List.filter_replicate] at *
  omega

theorem budget {P : Word} (p : 0<P.length) (m e : Nat) (w v : Word) :
    Weave.clock (machine P).compile (false,load m e w v) 2=amount P m e w.length v := by
  open Track.Timing in
  rw [clock_succ,sweep_cost _ _ _ p,first,clock_succ,sweep_cost _ _ _ p,levels,Weave.clock,
    load,List.length_append,List.length_append,ForwardLoom.B67.Parity.pair_length,
    dimensionFirst,List.length_singleton]
  simp [amount,Nat.add_assoc]

variable {P : Word} {m j h : Nat} {w : Word}

theorem positive (p : pulse P m j) : 0<P.length := by have := p.lt;rw [p.len];omega

theorem atTwo (p : pulse P m j) (h : Nat) (v : Word) :
    Weave.clock (machine P).compile (false,gated m h j w v) 2=base P m h j w.length v :=
  budget (positive p) ..

theorem large (P : Word) (m h j n : Nat) (v : Word) (i : Nat) :
    10≤rank P m h j n v i := by unfold rank base amount;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
