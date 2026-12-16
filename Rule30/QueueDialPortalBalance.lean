import Rule30.QueueDialParityResult
import Rule30.ForwardLoomB67ParityCounter

/-! A complemented second pass fixes both the initial width and the two-sweep clock cost for all prefixes at one even width. -/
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


def mirror (w : Word) := w.map (!·)

theorem parity (w : Word) : vote w=Parity.odd w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [ForwardLoom.Bobbin.Dispatch.parity,ih]
    have a : Parity.weight (b::w)=Parity.weight w+b.toNat := by
      cases b <;> simp [Parity.weight,Track.Timing.ones,List.filter_cons] <;> omega
    rw [Parity.odd,Parity.odd,a]
    cases b
    · simp
    rw [Bool.toNat_true]
    by_cases d : Parity.weight w%2=1
    · rw [decide_eq_true d,decide_eq_false (by omega : (Parity.weight w+1)%2≠1)];rfl
    rw [decide_eq_false d,decide_eq_true (by omega : (Parity.weight w+1)%2=1)];rfl

theorem matching {w : Word} (e : w.length%2=0) : vote (mirror w)=vote w := by
  have := Parity.reflected w
  rw [parity,parity,Parity.odd,Parity.odd,mirror,show Parity.weight (w.map (!·))%2=Parity.weight w%2 by omega]

theorem lengths (m : Nat) (w : Word) :
    (encode m w).length+(encode m (mirror w)).length=(2*m+1)*w.length := by
  induction w with
  | nil => simp [ForwardLoom.B67.Parity.code,mirror]
  | cons b w ih =>
    rw [mirror,List.map_cons,ForwardLoom.B67.Parity.code,ForwardLoom.B67.Parity.code,
      List.flatMap_cons,List.flatMap_cons,←ForwardLoom.B67.Parity.code,←ForwardLoom.B67.Parity.code,
      ←mirror,List.length_cons,List.length_append,List.length_append,Nat.mul_succ]
    cases b <;> simp [Track.Z] <;> omega

theorem weights (m : Nat) (w : Word) :
    Parity.weight (encode m w)+Parity.weight (encode m (mirror w))=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [mirror,List.map_cons,ForwardLoom.B67.Parity.code,ForwardLoom.B67.Parity.code,
      List.flatMap_cons,List.flatMap_cons,←ForwardLoom.B67.Parity.code,←ForwardLoom.B67.Parity.code,
      ←mirror]
    cases b <;> simp [Parity.weight,Track.Timing.ones,List.filter_append,Track.Z,List.filter_replicate] at * <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
