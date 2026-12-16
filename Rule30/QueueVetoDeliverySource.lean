import Rule30.QueueVetoDeliverySaved
import Rule30.CopperGuardRetryTrain

/-! A real Siren source. Reading the first high in a packet gives
a pair of highs. Reading the second gives a high followed by a low.
A productive unmarked command has two lows at either offset. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag)
set_option maxRecDepth 8192

def early (n : Nat) := 21+96*n
def late (n : Nat) := 22+96*(n+1)
def backlog (n : Nat) := Siren.render (Siren.train (24*n))
def liveTail := Siren.encode [false,true]
def before (b : Bool) (n : Nat) := (!b)::(!b)::false::(if b then liveTail else backlog n)
def after (b : Bool) (n : Nat) :=
  (!b)::false::(if b then liveTail else backlog (n+1)++Siren.flag)

theorem packet (n : Nat) : (current false (20+96*n)).tape=Siren.flag++backlog n := by
  rw [show 20+96*n=4*(5+24*n) by omega]
  exact (Copper.GuardRetry.copied _).1

theorem front (n : Nat) (b : Bool) :
    (current b (early n)).tape=before b n ∧ (current b (late n)).tape=after b n := by
  have e (d m : Nat) : current true (20+96*m+d)=current true (20+d) := by
    rw [show 20+96*m=20+8*(12*m) by omega,current,state,plus]
    change iterateSource CTS.next (current true (20+8*(12*m))) d=_
    rw [Copper.GuardRetry.quietCycle]
    exact (plus _ _ _).symm
  cases b
  · constructor
    · rw [show early n=20+96*n+1 by unfold early;omega,current,successor]
      change (CTS.next (current false (20+96*n))).tape=_
      have h := packet n
      cases y : current false (20+96*n) with
      | mk p w =>
        rw [y] at h
        change w=_ at h
        rw [h];rfl
    rw [show late n=4*(5+24*(n+1))+2 by unfold late;omega]
    exact (Copper.GuardRetry.copied _).2.1
  rw [show early n=20+96*n+1 by unfold early;omega,
      show late n=20+96*(n+1)+2 by unfold late;omega,e,e]
  exact ⟨rfl,rfl⟩

def socket : Copper.GuardFork.Socket := ⟨program,0,0,0⟩
def rate := socket.period
def stride := 5*rate
def stamp (b : Bool) := elapsed program (input b)
def tick (b : Bool) (i : Nat) := stride*stamp b i
def route (b : Bool) (i : Nat) (tape : Word) := stride*(age i tape-age 0 (input b))
def openAt (b : Bool) (n : Nat) := route b (early n) (before b n)
def sendAt (b : Bool) (n : Nat) := route b (late n) (after b n)

theorem schedule (b : Bool) (n : Nat) :
    openAt b n=tick b (early n) ∧ sendAt b n=tick b (late n) := by
  unfold openAt sendAt
  rw [←(front n b).1,←(front n b).2]
  exact ⟨rfl,rfl⟩

theorem positive : 0<rate := socket.clock.positive

end Rule30.QueueVeto.Delivery
