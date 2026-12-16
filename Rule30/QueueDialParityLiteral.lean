import Rule30.QueueDialParityPort

/-! Every input letter and its complement occupy distinct literal slots. The alignment budget is fixed by the width. -/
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


def offset (x : Word) := 148*x.length-8
def back (x : Word) := 160*x.length-6

theorem selected (v : Word) (i : Nat) (l : i<v.length) :
    (expand v)[4*i+2]?=v[i]? := by
  induction v generalizing i with
  | nil => simp at l
  | cons b v ih =>
    cases i
    · rfl
    case succ j =>
      rw [expand,show 4*(j+1)+2=4*j+2+1+1+1+1 by omega]
      simp only [List.getElem?_cons_succ]
      exact ih _ (by simp at l;omega)

variable {n : Nat} {x : Word}

theorem boundaryLength (h : Fits n x) :
    (edge (width x)).length=144*x.length-8 := by
  have p := boundWidth h
  simp only [edge,List.length_append,fixedLength _ p,padLength]
  unfold width at *;omega

theorem left (h : Fits n x) (i : Nat) (l : i<x.length) :
    (source x)[4*(offset x+i)+2]?=x[i]? := by
  have p := big h
  rw [source,selected _ _ (by rw [layoutLength h,offset];omega),layout,
    List.getElem?_append_left (by rw [List.length_append,boundaryLength h,middleLength x p,offset];omega),
    List.getElem?_append_right (by rw [boundaryLength h,offset];omega),boundaryLength h,
    show offset x+i-(144*x.length-8)=4*x.length+i by unfold offset;omega,middle,front,
    List.getElem?_append_left (by simp only [List.length_append,padLength];omega),
    List.getElem?_append_left (by rw [List.length_append,padLength];omega),
    List.getElem?_append_right (by rw [padLength];omega),padLength,Nat.add_sub_cancel_left]

theorem right (h : Fits n x) (i : Nat) (l : i<x.length) :
    (source x)[4*(back x+i)+2]?=(x.map (!·))[i]? := by
  have p := big h
  rw [source,selected _ _ (by rw [layoutLength h,back];omega),layout,
    List.getElem?_append_left (by rw [List.length_append,boundaryLength h,middleLength x p,back];omega),
    List.getElem?_append_right (by rw [boundaryLength h,back];omega),boundaryLength h,
    show back x+i-(144*x.length-8)=16*x.length+2+i by unfold back;omega,middle,front,
    List.getElem?_append_right (by simp only [List.length_append,padLength];omega),
    List.length_append,List.length_append,padLength,padLength,
    List.getElem?_append_right (by rw [barsLength];omega),barsLength,
    show 16*x.length+2+i-(4*x.length+x.length+(7*x.length+2))-4*x.length=i by omega,rear,
    List.getElem?_append_left (by rw [List.length_map];omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
