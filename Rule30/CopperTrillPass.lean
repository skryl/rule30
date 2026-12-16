import Rule30.CopperCodaResult
import Rule30.DoubleRelayBobbinTrackLatchPrelude

/-! The eight-phase latch with payload 11110. After dyadic thinning, three surviving bits select entry to the 40-command cycle by even parity. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

structure Pins where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

def even (u : Pins) := (!(u.a ^^ u.b)) ^^ u.c
def P : Word := [true,true,true,true,false]
def base (u : Pins) : Word :=
  [false,false,false,false,false,false,false,false,false,false,u.a,false,false,false,u.b,
    false,false,false,u.c,false,false]

def m := Track.Latch.machine P
def initial (u : Pins) : Weave.State := (false,base u)
def runM (u : Pins) := m.state (initial u)
def level (u : Pins) (i : Nat) := (runM u i).2.length

def entrance (u : Pins) : Nat := if u.a then 1320 else if u.b then 1320 else 880

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem enters (u : Pins) (a : even u=true) :
    runM u 6=(false,[false]) ∧ Weave.clock m.compile (initial u) 6=entrance u := by
  rcases u with ⟨b,c,d⟩
  cases b <;> cases c <;> cases d <;> revert a <;> decide +kernel

def loop (u : Pins) : Nat := if u.a && u.b then 5 else 8
def turns (u : Pins) : Nat := if u.a && u.b then 2 else 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem avoids (u : Pins) (a : even u=false) :
    runM u (loop u+turns u)=runM u (loop u) ∧ ∀i : Fin 12,2≤level u i.val := by
  rcases u with ⟨b,c,d⟩
  cases b <;> cases c <;> cases d <;> revert a <;> decide +kernel

end Rule30.Copper.Trill
