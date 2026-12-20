import Rule30.BobbinRelayRailTwentyThreeParallelFieldRegister

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A uniform, single raw zero pin. At the reference row each
operand field begins with zero. Nine ticks later that ray is
high exactly if the marker was already at the head. The test
requires neither the carry value nor any bound on the register.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i : Nat} {c a b : Bool} {op : Mode} {u : Trace}

def firstTrace (c z : Bool) := if z then register c else history.reverse

theorem headTrace (h : Running x n i c) : Future x n (firstTrace c (i==0)) := by
  cases i with
  | zero => exact h.mark.future
  | succ k =>
    have g := h.pulses
    rw [Nat.add_comm] at g
    have v := g.split.1
    change Future x n history.reverse
    rw [Future,List.reverse_reverse,List.length_reverse]
    exact v

theorem zeroBit (h : Running x n i c) (d : x n=false) : steps x 9 n=(i==0) := by
  let f := firstTrace c (i==0)
  have l : (f.take 9).reverse.length=9 := by
    unfold f
    cases c <;> cases (i==0) <;> rfl
  have t := Live.split (x:=x) (n:=n) (u:=(f.take 9).reverse) (a:=f.drop 9)
    (by rw [List.reverse_reverse,List.take_append_drop];exact headTrace h)
  have p := t.1
  rw [At,l] at p
  change drop (steps x 9) n 0=_
  rw [Repeat.before,p]
  have z : ∀j<1,drop x n j=(0:Nat).testBit j := by
    intro j hj
    have y : j=0 := by omega
    subst j
    exact d
  have y := fillLocalMany z (f.take 9).reverse 0 (by decide)
  rw [Repeat.many_ok] at y
  refine y.trans ?_
  unfold f
  cases c <;> cases (i==0) <;> decide +kernel

theorem zeroAt (h : Running x n i c)
    (d : drop x n=prefixTape (command a b op) s) : steps x 9 n=(i==0) := by
  apply zeroBit h
  change drop x n 0=_
  rw [d]
  cases a <;> rfl

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
