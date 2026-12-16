import Rule30.CouplerSealCode

/-! A single stationary column distinguishes these orbits.
At an eastern wake all sites farther east are known blank.
The westernmost bound comes from the undisturbed exterior
and a full period. Between these two boundaries a rightmost
disagreement reaches the column at speed one. -/
namespace Rule30.Coupler.Seal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)

variable (P u : Word)
def tip := east (label P u)+offset (label P u) u

theorem positive : 0<tip P u := by unfold tip east Current.offset;omega

theorem high : (code P).row u (tip P u)=true := by
  rw [installed,setup,slide,Current.origin,tip,
    show east (label P u)+offset (label P u) u+ -offset (label P u) u=east (label P u) by omega,
    Clock.fixed _ _ _ (by change 0≤_;unfold east;omega)]
  exact led _

theorem blank (i : Int) (h : tip P u<i) : (code P).row u i=false := by
  rw [installed]
  apply Current.east
  unfold tip east at h
  unfold Current.endAt
  omega

theorem wake (t : Nat) : Chorus.Wake ((code P).row u) (tip P u+↑t) t := by
  refine ⟨(Pulse.dark (blank P u) t).1.trans (high P u),?_⟩
  intro j h
  have r := (Pulse.dark (blank P u) j).2 (tip P u+↑t-↑j) (by omega)
  rw [frame,Int.sub_add_cancel] at r
  exact r

def seen (t : Nat) := slide (run ((code P).row u) t) (tip P u+↑t)

theorem right (t : Nat) (i : Int) (h : 0<i) : seen P u t i=false := by
  rw [seen,slide,show i+(tip P u+↑t)=i+tip P u+↑t by omega]
  exact (Pulse.dark (blank P u) t).2 _ (by omega)

theorem left (t : Nat) (i : Int) (h : i+tip P u+2*↑t<0) :
    seen P u t i=bit (47+i+tip P u+40*↑t) := by
  have f (s : Nat) (j : Int) (a : j+↑s<0) :
      run ((code P).row u) s j=bit (47+j+39*↑s) := by
    induction s generalizing j with
    | zero => rw [run,installed,Current.west _ _ _ (by omega)];simp
    | succ s ih =>
      rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
        show 47+(j-1)+39*↑s=47+j+39*↑s-1 by omega,
        show 47+(j+1)+39*↑s=47+j+39*↑s+1 by omega,Queue.Flare.tick]
      congr 1;omega
  rw [seen,slide,f _ _ (by omega)]
  congr 1;omega

def width (t : Nat) := (tip P u+2*↑t).toNat

def record (t j : Nat) := run ((code P).row u) (t+j) (tip P u+↑t)

theorem measured (t j : Nat) : record P u t j=run (seen P u t) j 0 := by
  rw [record,seen,run_add,slideRun,slide,Int.zero_add]

end Rule30.Coupler.Seal
