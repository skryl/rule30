import Rule30.QueueDialParityTile

/-! The repeated 8-cell output has a high exactly at the selected odd half-pair positions. -/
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


def bar : Word := [false,false,true,true,false,false,false,false]

theorem moreBars (n : Nat) :
    grow (bars (n+1))=bar++grow (bars n) := by
  rw [bars,List.replicate_succ,List.flatten_cons,flat]
  rfl

theorem barLength (n : Nat) : (grow (bars n)).length=8*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [moreBars,List.length_append,ih,show bar.length=8 from rfl];omega

theorem barsLength (n : Nat) : (bars n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bars,List.replicate_succ,List.flatten_cons,List.length_append]
    change 4+(bars n).length=_
    omega

theorem bit (n i : Nat) (l : i<8*n) :
    (grow (bars n))[i]?=bar[i%8]? := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [moreBars]
    by_cases u : i<8
    · rw [List.getElem?_append_left (by exact u),Nat.mod_eq_of_lt u]
    rw [List.getElem?_append_right (by change 8≤_;omega),show bar.length=8 from rfl,
      ih _ (by omega),show (i-8)%8=i%8 by omega]

theorem aligned {n s : Nat} (p : n%2=0) (l : s<n) :
    (grow (bars n))[4*(n-s)-2]?=some (decide (s%2=1)) := by
  rw [bit _ _ (by omega)]
  by_cases u : s%2=1
  · rw [show (4*(n-s)-2)%8=2 by omega,decide_eq_true u];rfl
  rw [show (4*(n-s)-2)%8=6 by omega,decide_eq_false u];rfl

def fixed (M : Nat) := zeros (M-2)++[true]++zeros (M-3)

theorem fixedLength (M : Nat) (p : 3<M) : (fixed M).length=2*M-4 := by
  simp only [fixed,List.length_append,padLength,List.length_cons,List.length_nil]
  omega

theorem fixedAt (M : Nat) (p : 3<M) : Samples M (fixed M) [false,true] := by
  have f : grow (fixed M)=zeros (M-2)++(payload++zeros (M-3)) := by
    rw [fixed,flat,flat,blank,blank,List.append_assoc]
    rfl
  rw [Samples,f]
  constructor
  · rw [List.length_append,List.length_append,padLength,padLength,
      show Duplex.P.length=5 from rfl,show [false,true].length=2 from rfl]
    omega
  intro i l
  change i<2 at l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [Nat.mul_zero,List.getElem?_append_left (by rw [padLength];omega),blankAt _ _ (by omega)];rfl
  rw [Nat.mul_one,List.getElem?_append_right (by rw [padLength];omega),
    padLength,show M-(M-2)=2 by omega]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
