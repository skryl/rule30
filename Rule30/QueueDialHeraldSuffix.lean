import Rule30.QueueDialHeraldDecode

/-! The paired payload copy lies strictly behind the selected position for either outcome. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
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

open ForwardLoom.B67.Parity (leaves tile stride cost choose)
open Portal (mirror generated gated prepared rank)
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "zeros" => Track.Z
local notation "chooseBit" => ForwardLoom.B67.Parity.code
open Factor (Device)

def front (P : Word) (m h j : Nat) (w v : Word) :=
  leaves P m false w ++ (Portal.prepared m h j w.length v).flatMap (Track.emit P)

def back (P : Word) (m h : Nat) (w : Word) :=
  leaves P m (vote w) (mirror w) ++ zeros (ForwardLoom.B67.Parity.right m h w.length)

theorem divided (P : Word) (m h j : Nat) (w v : Word) :
    generated P m h j w v=front P m h j w v++back P m h w := by
  rw [front,List.append_assoc];rfl

variable {P v w : Word} {m j h i : Nat}

theorem ahead (p : pulse P m j) (g : fits m h w.length) (a : i<v.length) :
    stride h*i+stride h/2 < (front P m h j w v).length := by
  have z := Nat.mul_le_mul_left (stride h) a
  rw [Nat.mul_succ] at z
  have l : 0<stride h := Nat.two_pow_pos _
  rw [front,List.length_append,Portal.prepared,
    ForwardLoom.B67.Parity.tile_width p.len (ForwardLoom.B67.Parity.space m j h _ g)]
  omega

theorem behind (p : pulse P m j) {x y : Word} (u : Word) (e : x.length=y.length)
    (g : fits m h (labels u x).length) (a : i<v.length)
    (d : (generated P m h j (labels u x) v).drop (stride h*i+stride h/2)=
        (generated P m h j (labels u y) v).drop (stride h*i+stride h/2)) : x=y := by
  have l : (labels u x).length=(labels u y).length := by rw [width,width,e]
  have f : (front P m h j (labels u x) v).length=(front P m h j (labels u y) v).length := by
    have z := (ForwardLoom.B67.Parity.sizes P m p.len (labels u x)).1
    have t := (ForwardLoom.B67.Parity.sizes P m p.len (labels u y)).1
    rw [ballot,l] at z
    rw [ballot] at t
    rw [front,front,List.length_append,List.length_append,l];omega
  have k := ahead p g a
  rw [divided,divided,List.drop_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega)] at d
  have b := List.append_inj_right d (by rw [List.length_drop,List.length_drop,f])
  rw [back,back,l,ballot,ballot,labels,labels,mirror,mirror,
    List.map_append,List.map_append,←mirror,←mirror,←mirror,reflected,reflected,
    split p,split p] at b
  have z := List.append_cancel_left (List.append_cancel_right b)
  have r := unique p _ _ _ (by simp [mirror,e]) z
  simpa [mirror,Function.comp_def] using congrArg mirror r

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
