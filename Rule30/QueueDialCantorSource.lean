import Rule30.QueueDialCantorVeto

/-! The phase-two warning writes a literal X0 and its duration dwarfs the launch window. All lanes reach the real empty command before the report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000


def written : Word := List.replicate 9 false++Weave.input [false]
def Warn (P w : Word) (j : Nat) := iterateSource CTS.next (Track.boundary P w) j=warning P

variable (P w : Word) (h j t : Nat)
local notation "input" => Weave.input

theorem output (e : Warn P w j) :
    tapeAt (program P) (input w) j=ten ∧ tapeAt (program P) (input w) (j+1)=written := by
  unfold Warn at e
  change (iterateSource CTS.next (Track.boundary P w) j).tape=ten ∧
    (iterateSource CTS.next (Track.boundary P w) (j+1)).tape=written
  rw [Code.plus,e]
  exact ⟨rfl,rfl⟩

theorem writes (l : j≤h) (e : Warn P w j) :
    instant P (input w) h j t j=delay P (input w) h+slot j t ∧
    instant P (input w) h j t (j+1)=delay P (input w) h+slot j t+524289*stride P (input w) h j := by
  have y := (output P w j e)
  have d : age (j+1) written=epoch j+524289*2^j := by
    rw [age,show Binary.body written=131583 by decide,Nat.pow_succ,epoch]
    omega
  refine ⟨(appointment P (input w) h j t l).mpr y.1,?_⟩
  rw [instant,y.2,d,←Nat.add_assoc (waitAt h j),offset h j l,Nat.mul_add,←factor,
    stride,Nat.mul_left_comm _ 524289]
  omega

theorem lifetime (a : Track.Approaches P w) (g : 0<P.length) (e : Warn P w j) :
    Track.Ends (Track.boundary P w) (j+30) ∧ live (program P) (input w) (j+30) := by
  have y := (a.thirty g j).mp e
  exact ⟨y,fun i b r => Nat.not_le_of_lt b ((y i).mp r)⟩

theorem lit (j : Nat) (l : j≤h) (e : Warn P w j) :
    Hit (trace (row P (input w) h) 2) (due P (input w) h) ∧
    Flare.Cut.PulseAt (run (row P (input w) h) (launch P (input w) h)) (anchor P (input w) h) false :=
  (route P (input w) h).1 ⟨j,l,(output P w j e).1⟩

theorem stopped (a : Track.Approaches P w) (g : 0<P.length) :
    Quota.alarm (row P (input w) h) ↔ ∃k,k≤h ∧ Warn P w k := by
  rw [detects,Quota.warningAt _ _ _ a g];rfl

theorem precise (a : Track.Approaches P w) (g : 0<P.length) :
    Quota.alarm (row P (input w) h) ↔ ∃k,k≤h+30 ∧ Track.Ends (Track.boundary P w) k := by
  rw [detects,Quota.exhausts _ _ _ a g]

theorem laterThan (l : j≤h) (u : t<143) {k : Nat} (b : k≤h+30) (z : tapeAt (program P) w k=[]) :
    instant P w h j t k<due P w h := by
  have r := window h l u
  have q : station P w h=duration P w h+1+delay P w h := rfl
  have v : waitAt h j+age k []≤height h+height h := by
    have e := Nat.pow_le_pow_right (by decide : 0<2) b
    rw [waitAt,age,show Binary.body []=0 from rfl,height]
    omega
  have d := Nat.mul_le_mul_left (pace P w h) v
  rw [Nat.mul_add _ (height h) _,←factor] at d
  have m := (large P w h j l).2
  unfold boost at m
  unfold count at r
  rw [instant,z,due,opening,Lead.due]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
