import Rule30.QueueDialPortalBalance

/-! The two generated regions that flank the continuation keep fixed combined length. -/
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

def inside (m e : Nat) (w v : Word) :=
  encode m w ++ (pair v ++ (encode m (mirror w) ++ Track.Z (2*e)))

def load (m e : Nat) (w v : Word) := pair (inside m e w v) ++ [false]

def cargo (P : Word) (m e : Nat) (w v : Word) :=
  leaves P m false w ++ (v.flatMap (Track.emit P) ++ (leaves P m (vote w) (mirror w) ++ Track.Z e))

theorem first (P : Word) (m e : Nat) (w v : Word) :
    (machine P).turn (false,load m e w v)=(true,inside m e w v ++ [false]) := by
  rw [load,Track.halve,ForwardLoom.B67.Parity.pair_thin,List.length_append,ForwardLoom.B67.Parity.pair_length,List.length_singleton]
  exact Prod.ext (decide_eq_true (by omega)) rfl

theorem second (P : Word) (m e : Nat) (h : P.length=2*m) (w v : Word) (z : w.length%2=0) :
    (machine P).turn (true,inside m e w v ++ [false])=(false,cargo P m e w v) := by
  have a := (ForwardLoom.B67.Parity.channel P m h false w).1
  have b := (ForwardLoom.B67.Parity.channel P m h (vote w) (mirror w)).1
  rw [Bool.false_xor,Bool.not_false] at a
  rw [matching z,Bool.xor_self,Bool.not_false] at b
  change (machine P).walk true true (_ ++ [false])=_
  simp only [inside,List.append_assoc,Weave.Machine.append,a,b,ForwardLoom.B67.Parity.pair_walk,ForwardLoom.B67.Parity.run_zero]
  change (false,_ ++ (_ ++ (_ ++ (Track.Z e ++ []))))=_
  rw [List.append_nil]
  rfl

theorem flow (P : Word) (m e : Nat) (h : P.length=2*m) (w v : Word) (z : w.length%2=0) :
    (machine P).state (false,load m e w v) 2=(false,cargo P m e w v) := by
  change (machine P).turn ((machine P).turn (false,load m e w v)) = _
  rw [first,second P m e h w v z]


theorem total (P : Word) (m e : Nat) (h : P.length=2*m) (w v : Word) (z : w.length%2=0) :
    (cargo P m e w v).length=2*(m*w.length)+(v.flatMap (Track.emit P)).length+e := by
  have a := (ForwardLoom.B67.Parity.sizes P m h w).1
  have b := (ForwardLoom.B67.Parity.sizes P m h (mirror w)).2
  rw [matching z,show (mirror w).length=w.length from List.length_map _] at b
  simp only [cargo,List.length_append,Track.Z_length]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
