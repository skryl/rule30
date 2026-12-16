import Rule30.QueueDialHeraldEscort

/-! Each generated doublet is a literal payload or a blank word of the same width. Reading the pulse position recovers its selector. -/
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

def symbol (P : Word) (m : Nat) (b : Bool) := if b then P else zeros (2*m)

theorem paired (P : Word) (m : Nat) (b q : Bool) (w : Word) :
    leaves P m q (b::b::w)=symbol P m b++leaves P m q w := by
  rw [leaves,ForwardLoom.B67.Parity.code,List.flatMap_cons,List.flatMap_cons,
    ←List.append_assoc,Weave.Machine.append,←ForwardLoom.B67.Parity.code]
  cases b
  · rw [if_neg (by decide),←Track.Z_add,show 2*m+2*m=2*(2*m) by omega,
       ForwardLoom.B67.Parity.run_zero]
    rfl
  rw [if_pos rfl,show [true]++[true]=ForwardLoom.B67.Parity.pair [true] from rfl,
    ForwardLoom.B67.Parity.pair_walk,List.flatMap_singleton]
  rfl

variable {P : Word} {m j : Nat}

theorem blockSize (p : pulse P m j) (b : Bool) : (symbol P m b).length=2*m := by
  cases b
  · exact Track.Z_length _
  exact p.len

theorem read (p : pulse P m j) (b : Bool) : (symbol P m b)[j]?=some b := by
  cases b
  · exact List.getElem?_replicate_of_lt p.lt
  exact p.hit

theorem unique (p : pulse P m j) (q : Bool) (x y : Word) (h : x.length=y.length)
    (f : leaves P m q (blocks x)=leaves P m q (blocks y)) : x=y := by
  induction x generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero h.symm).symm
  | cons b x ih =>
    cases y with
    | nil => simp at h
    | cons c y =>
      rw [blocks,blocks,paired,paired,paired,paired] at f
      obtain ⟨e,g⟩ := List.append_inj f (by rw [blockSize p,blockSize p])
      have a : b=c := Option.some.inj (by rw [←read p b,e,read p])
      subst c
      exact congrArg (List.cons b) (ih y (by simpa using h) (List.append_cancel_left g))

theorem split (p : pulse P m j) (q : Bool) (u x : Word) :
    leaves P m q (u++x)=leaves P m q u++leaves P m (q ^^ vote u) x := by
  rw [leaves,ForwardLoom.B67.Parity.code,List.flatMap_append,←ForwardLoom.B67.Parity.code,
    Weave.Machine.append,(ForwardLoom.B67.Parity.channel P m p.len q u).1]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Herald
