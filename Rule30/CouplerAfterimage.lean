import Rule30.CouplerChorusColumn
import Rule30.TrackBeaconCompare

/-! Time-zero histories of any group of stations at or beyond
the initial right edge. A later load has a translated copy in
the earlier load. The entire discrepancy in the prior history
of the group is a common prefix of zeros. -/
namespace Rule30.Coupler.Afterimage
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open Ruler (frame)
open Queue.Flare.Mill (slide slideRun)
open Current (boot offset setup encode origin)
open Chorus (Wake wakeSite)
set_option maxHeartbeats 92000
set_option maxRecDepth 6200
set_option Elab.async false

def edge (P w : Word) := Chorus.east P+offset P w

def Match (x y : Row) (d : Nat) (s : Int) :=
  (∀t,t<d → run x t (s-39*↑d)=false) ∧
  ∀t,run x (d+t) (s-39*↑d)=run y t s

variable {P u v : Word} {d : Nat} {s : Int}

theorem bound (P u : Word) (i : Int) (l : edge P u<i) : setup P u i=false := by
  apply Current.east
  unfold Current.endAt
  unfold edge Chorus.east at l;omega

theorem episode (g : boot P v=boot P u+d) (t : Nat) (s : Int) :
    run (setup P u) (d+t) (s-39*↑d)=run (setup P v) t s := by
  have h := congrFun (Ruler.add (Current.yard P) (boot P u) (d+t))
    (s-39*↑d+ -offset P u-↑(d+t:Nat))
  have k := congrFun (Ruler.add (Current.yard P) (boot P v) t)
    (s+ -offset P v-↑t)
  have a (w : Word) : origin P w=frame (Current.yard P) (boot P w) := rfl
  rw [frame,frame,Int.sub_add_cancel] at h
  rw [frame,frame,Int.sub_add_cancel] at k
  rw [setup,setup,slideRun,slideRun,slide,slide,a,a,←h,←k,g,←Nat.add_assoc]
  apply congrArg (run (Current.yard P) (boot P u+d+t))
  unfold offset
  rw [g]
  omega

theorem translated (g : boot P v=boot P u+d) (l : edge P v≤s) :
    Match ((encode P).row u) ((encode P).row v) d s := by
  rw [Current.installed,Current.installed]
  refine ⟨?_,fun t => episode g t _⟩
  intro t f
  have h : edge P u<s-39*↑d-↑t := by
    unfold edge offset at *
    rw [g] at l
    omega
  have e := (Pulse.dark (bound P u) t).2 _ h
  rw [frame,Int.sub_add_cancel] at e
  exact e

end Rule30.Coupler.Afterimage
