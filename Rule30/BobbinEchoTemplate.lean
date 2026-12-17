import Rule30.BobbinCrossingResult
import Rule30.CompassQueueFastFilm

/-! The next two generated highs use two additional physical taps on the same row. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def band := 433542797550762289
def small := 1693526552932665
def carrier (n : Nat) := Crossing.clock n true true
def start (n : Nat) := Crossing.row n true true
def actual (n : Nat) := run (start n)
def front (d : Nat) := pin-↑d
def site (n t d : Nat) := point n t (front d)
def trial (n d s : Nat) := QueueVeto.Frontier.Trace.edit (start n) s (site n s d)
def tick (i : Nat) := Pin.time true true i

theorem coordinates (n t d : Nat) : site n t d=↑t-↑(due n)-↑d := by
  unfold site point front Crossing.base
  omega

theorem upper : band >>> 21=206729315543 ∧
    (∀ j : Fin 21,band.testBit j.val=ground 4 (21-j.val)) ∧
    band >>> 8=small := by decide +kernel

theorem anchored (n : Nat) :
    Top (frame (Crossing.load n true true) (due n)) (front 21) band := by
  intro i
  by_cases h : i<21
  · have e := Crossing.lower (n:=n) (21-i)
    rw [frame,show front 21+↑i+↑(due n)=Crossing.base n-↑(21-i:Nat) by unfold front Crossing.base;omega,e]
    exact (upper.2.1 ⟨i,h⟩).symm
  have f := Crossing.atDue n true true
  rw [show front 21+↑i=pin+↑(i-21:Nat) by unfold front;omega,f,
    show Crossing.result true true=band >>> 21 by decide +kernel,
    Nat.testBit_shiftRight,show 21+(i-21)=i by omega]

theorem mid (n : Nat) :
    Top (frame (Crossing.load n true true) (due n)) (front 13) small := by
  have e := (anchored n).higher 8
  rwa [show front 21+↑(8:Nat)=front 13 by decide,upper.2.2] at e

theorem step11 : walk small (256*2^11)=(small ^^^ 1) :=
  Queue.Fast.Film.verify (w:=51) (n:=20) (by decide +kernel)


end Rule30.ForwardLoom.Bobbin.Fifo.Echo
