import Rule30.CopperGuardBoundaryResult

/-!
The first stationary alarm waits beyond the entire second raw
generation, including completion of the selected write and all
remaining records. Its fixed spatial test also starts no earlier
than that generation boundary.
-/
namespace Rule30.Copper.GuardBoundary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

open Track (machine thin)
open Track.Shape (table)
open Track.Fixed (source)
open GuardPier (post rank span)

theorem sweep (P w : Word) :
    (state (table P) (Weave.input w) (20*w.length)).tape=Weave.input (thin w) := by
  have u : Weave.cost (machine P).compile (false,w)=20*w.length := by
    change 8*w.length+(middle P w).length=_
    rw [size]
    omega
  rw [state,←Track.Shape.start,←u,Weave.step,Weave.Machine.exactly,Track.halve]
  rfl

theorem upper (k : Nat) (v : Word) : age k v≤2^(k+(v.length+3)) := by
  rw [age,Nat.pow_add]
  apply Nat.mul_le_mul_left
  have e := (Queue.Binary.bounds v).2
  have h := Nat.two_pow_pos (v.length+1)
  rw [show v.length+3=v.length+1+2 by omega,Nat.pow_add]
  omega

theorem safe (u v : Word) (n q : Nat) (hu : u.length=8*n) (hv : v.length≤4*n+4)
    (hq : 1≤q) :
    age (20*n) v ≤ 2^(u.length+(12*q+2)+1)*GuardPier.square u := by
  apply Nat.le_trans (upper _ _)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (GuardPier.minimum u))
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable (x y : Nat)
def turn := 20*(data x y).length

theorem next : (queue x y (turn x y)).tape=Weave.input (thin (data x y)) := by
  rw [queue,show tape x y=Weave.input (data x y) from rfl]
  exact sweep Track.Fixed.P _

theorem presentNext : active x y (turn x y) := by
  intro k l h
  have e : (queue x y (turn x y)).tape=[] :=
    Track.halt_later (x:=CTS.initial source (tape x y)) h (Nat.le_of_lt l)
  have s := congrArg List.length e
  have d := GuardPrompt.many x y
  rw [records] at d
  rw [next,Weave.length,Track.thin_length,List.length_nil] at s
  omega

theorem roomNext {k : Nat} (l : GuardPier.square (tape x y)≤2*k+1) :
    distance source (age 0 (tape x y))+atTime x y (turn x y)≤post source (command x y) k := by
  have a : (reader x y).E=age 0 (tape x y) := rfl
  have e := (Queue.Binary.reaches a (presentNext x y)).2.1
  rw [a] at e
  have v : (queue x y (turn x y)).tape.length≤4*(data x y).length+4 := by
    rw [next,Weave.length,Track.thin_length]
    omega
  have b := safe _ _ _ (slot y) (records x y) v (by have := fromReference y;omega)
  rw [atTime,tick,distance,distance,←Nat.mul_add,e,post,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans b (Nat.mul_le_mul_left _ l))

theorem afterGeneration (h : y<x) :
    command x y<turn x y ∧ ∃d,Flight source (tape x y) (position x y) (command x y) d ∧
      atTime x y (turn x y)+span source≤issue x y+d := by
  obtain ⟨k,b,g⟩ := openPort x y h
  obtain ⟨d,f⟩ := arrival x y h
  refine ⟨(hit x y h).2.1,d,f,?_⟩
  have u := f.cross
  rw [GuardPier.pin,GuardPier.place,GuardPier.drift,g,GuardPier.sameTap] at u
  obtain ⟨_,m,n⟩ := deep source (show 25≤rank (command x y) by unfold rank;omega)
  have r := roomNext _ _ b
  have c := room x y
  unfold issue atTime
  rw [atTime] at r
  omega

end Rule30.Copper.GuardBoundary
