import Rule30.QueueDialParityMiddle

/-! One pair of substitution sweeps produces a word whose every sixteenth-width bit spells the Duplex block with the computed bit at index ten. -/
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


def width (x : Word) := 16*x.length
def edge (M : Nat) := zeros (M*1)++fixed M++zeros (M*2)++fixed M++zeros (M*2)
def layout (x : Word) := edge (width x)++middle x++zeros (width x*6)
def Fits (n : Nat) (x : Word) := x.length=2^(n+1)

variable {n : Nat} {x : Word}

theorem big (h : Fits n x) : 0<x.length := h.symm ▸ Nat.two_pow_pos _
theorem even (h : Fits n x) : x.length%2=0 := by rw [show x.length=_ from h,Nat.pow_succ];omega
theorem period (h : Fits n x) : 2^(n+5)=width x := by
  rw [width,show x.length=_ from h,show n+5=n+1+4 by omega,Nat.pow_add,Nat.mul_comm]
theorem boundWidth (h : Fits n x) : 3<width x := by have := big h;unfold width;omega

theorem border (M : Nat) (p : 3<M) :
    Samples M (edge M) [false,false,true,false,false,false,true,false,false] := by
  have j := fixedAt M p
  have z := silent M 2 (by omega)
  exact joined (joined (joined (joined (silent M 1 (by omega)) j) z) j) z

theorem grid (h : Fits n x) :
    Samples (width x) (layout x) (Duplex.block (odd x) false) :=
  joined (joined (border _ (boundWidth h)) (middleAt x (big h) (even h)))
    (silent _ 6 (by have := boundWidth h;omega))

theorem fitsBlock (h : Fits n x) :
    Duplex.Good (n+5) (odd x) false (grow (layout x)) := by
  have z := grid h
  rw [Duplex.Good,period h]
  exact ⟨z.1,fun i => z.2 _ i.isLt⟩

theorem layoutLength (h : Fits n x) : (layout x).length=264*x.length-8 := by
  have l := boundWidth h
  simp only [layout,edge,List.length_append,padLength,fixedLength _ l,middleLength x (big h)]
  unfold width at *;omega

theorem outLength (h : Fits n x) : (grow (layout x)).length=272*x.length := by
  rw [(fitsBlock h).1,period h,width];omega

theorem layoutWeight (h : Fits n x) : weight (layout x)=2*x.length+2 := by
  have z := outLength h
  rw [expansion,layoutLength h] at z
  have := big h;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
