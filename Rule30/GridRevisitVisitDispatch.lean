import Rule30.GridRevisitVisitDispatchCheck

/-!
Two residue classes on the original finite input generate an identical 17-ray launcher, an argument and five rays of an unbounded western suffix. The gate supplies its argument from the sum.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Dispatch

open Stage

variable {x : Tape} {a n i k : Nat} {s b d c : Bool}

def odd (k : Nat) := k%2==1
def sum (s : Bool) (k : Nat) := 8192*k+which s

theorem epoch_eq (s : Bool) (k : Nat) : sum s k % 32768=epoch s (odd k) (odd (k/2)) := by
  unfold sum epoch odd which
  have z : k%2=0 ∨ k%2=1 := by omega
  have w : k/2%2=0 ∨ k/2%2=1 := by omega
  cases s <;> rcases z with e|e <;> rcases w with f|f <;> simp [e,f] <;> omega

def Pins (x : Tape) (n : Nat) (s b d : Bool) (c : Bool) :=
  x (n+13)=c ∧ Window x (n+14) 17 (Socket.code .direct).testBit ∧
  Window x (n+31) 5 (top s b d).testBit

theorem phaseHit (h : Both x n 0 3 true a) (g : a%32768=epoch s b d) (j : Nat) (l : j<36) :
    steps x 10 (n+j)=(code36 s b d).testBit j := by
  change drop (steps x 10) n j=_
  have w := grid (a/64)
  rw [show index (a/64)=index (epoch s b d/64) by
    apply Fin.ext;unfold index;simp only;omega] at w
  have u := fillLocalMany w (stack (epoch s b d%64))
  rw [add,show 64*(a/64)+epoch s b d%64=a by omega,Repeat.many_ok] at u
  rw [Logic.record h 10 (by decide),fillLocalMany u _ j l,Repeat.many_ok,←arrived,
    Nat.testBit_mod_two_pow,decide_eq_true l]
  rfl

theorem openPins (h : Both x n 0 3 true (sum s k)) :
    Pins (steps x 10) n s (odd k) (odd (k/2)) s := by
  obtain ⟨v,p,y⟩ := emitted s (odd k) (odd (k/2))
  have e := phaseHit h (epoch_eq s k)
  refine ⟨(e 13 (by decide)).trans v,?_,?_⟩
  · intro j l
    rw [Nat.add_assoc,e _ (by omega)]
    exact p ⟨j,l⟩
  · intro j l
    rw [Nat.add_assoc,e _ (by omega)]
    exact y ⟨j,l⟩

theorem Pins.transfer (h : Pins x n s b d c) : Future x (n+31) (Socket.data c) := by
  have e := Socket.transfer (n:=n+12) (m:=.direct) h.2.1
  change Future x (n+31) (Socket.data (x (n+13))) at e
  rwa [h.1] at e

theorem Pins.launch (h : Pins x n s b d c) :
    Primed (steps x 4) (n+31) Pick.pulse 0 (Turn.lead c) := by
  obtain ⟨f,g⟩ := Live.split (u:=Pick.pulse.take 4) (a:=Turn.lead c) h.transfer
  exact ⟨rfl,f,rfl,g⟩

theorem Pins.replace (h : Pins x n s b d c) (v : Bool) :
    Pins (RingScan.replace x (n+13) v) n s b d v := by
  refine ⟨if_pos rfl,?_,?_⟩
  · intro j l
    rw [RingScan.replace,if_neg (by omega)]
    exact h.2.1 _ l
  · intro j l
    rw [RingScan.replace,if_neg (by omega)]
    exact h.2.2 _ l

theorem prepare (h : a+17+i=sum s k) :
    Pins (steps (input i a 3 true) (time i+10)) (port i) s (odd k) (odd (k/2)) s := by
  have t := Logic.terminal i a 3 true
  rw [h] at t
  rw [steps_add]
  exact openPins t

theorem launch (h : a+17+i=sum s k) :
    Primed (steps (input i a 3 true) (time i+14)) (port i+31) Pick.pulse 0 (Turn.lead s) := by
  rw [show time i+14=time i+10+4 from rfl,steps_add]
  exact (prepare h).launch

end Dispatch

end Rule30.Grid.Revisit.Visit
