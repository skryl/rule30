import Rule30.QueueDialParityBars

/-! Every high moves the generated marker train by four. The complemented copy behind it restores the length. -/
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


def front (x : Word) := zeros (4*x.length)++x++zeros (7*x.length+2)
def rear (x : Word) := x.map (!·)++zeros (7*x.length-2)
def middle (x : Word) := front x++(bars x.length++rear x)

theorem frontLength (x : Word) :
    (grow (front x)).length=12*x.length+4*weight x+2 := by
  rw [front,flat,flat,blank,blank,List.length_append,List.length_append,padLength,padLength,expansion]
  omega

theorem middleLength (x : Word) (p : 0<x.length) : (middle x).length=24*x.length := by
  simp only [middle,front,rear,List.length_append,padLength,List.length_map,barsLength]
  omega

theorem total (x : Word) (p : 0<x.length) : (grow (middle x)).length=32*x.length := by
  rw [middle,flat,flat,List.length_append,frontLength,List.length_append,barLength,
    rear,flat,blank,List.length_append,padLength,expansion,List.length_map]
  have := reflected x;omega

theorem sampled (x : Word) (h : x.length%2=0) :
    (grow (middle x))[16*x.length]?=some (odd x) := by
  have v := bound x
  rw [middle,flat]
  by_cases l : weight x=x.length
  · rw [List.getElem?_append_left (by rw [frontLength];omega),front,flat,blank,
        List.getElem?_append_right (by rw [flat,blank,List.length_append,padLength,expansion];omega),
        flat,blank,List.length_append,padLength,expansion,blankAt _ _ (by omega),
        odd,l,h];rfl
  rw [List.getElem?_append_right (by rw [frontLength];omega),frontLength,
    show 16*x.length-(12*x.length+4*weight x+2)=4*(x.length-weight x)-2 by omega,
    flat,List.getElem?_append_left (by rw [barLength];omega)]
  exact aligned h (by omega)

theorem middleAt (x : Word) (p : 0<x.length) (h : x.length%2=0) :
    Samples (16*x.length) (middle x) [false,odd x] := by
  rw [Samples,total x p,show [false,odd x].length=2 from rfl]
  refine ⟨by omega,?_⟩
  intro i l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [Nat.mul_zero,middle,flat,front,flat,flat,blank,List.append_assoc,List.append_assoc,
      List.getElem?_append_left (by rw [padLength];omega),blankAt _ _ (by omega)];rfl
  rw [Nat.mul_one,sampled x h];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
