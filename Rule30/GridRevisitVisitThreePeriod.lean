import Rule30.GridRevisitVisitThreeLane

/-!
A packed rotation exchanging the pages at the seam. It implies a closed formula for the 38-ray register state at each instruction boundary.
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

namespace Three
open Dispatch

set_option exponentiation.threshold 24576

def runPage (b : Bool) : Nat → Nat
  | 0 => board b
  | j+1 => execute history (runPage b j)

def turn (b : Bool) := ((board b) >>> 40) ||| (part (board (!b)) 0 <<< 20440)
def highPage (n : Nat) := n/512%2==1
def laneIndex (n : Nat) := Dispatch.index n
def entry (n : Nat) := part (board (highPage n)) (laneIndex n) >>> 2

theorem pageCycle (b : Bool) : runPage b 64=turn b := by
  cases b <;> decide +kernel

private theorem table (b : Bool) :
    ∀i : Fin 512,part (board b) i=(part (board b) i >>> 2) <<< 2 ∧
      part (turn b) i=part (board (if i.val=511 then !b else b)) (laneIndex (i.val+1)) := by
  cases b <;> decide +kernel

theorem current (n : Nat) :
    part (board (highPage n)) (laneIndex n)=entry n <<< 2 :=
  (table (highPage n) (laneIndex n)).1

theorem progress (n : Nat) : part (turn (highPage n)) (laneIndex n)=entry (n+1) <<< 2 := by
  rw [(table _ _).2,←current]
  have x : laneIndex ((laneIndex n).val+1)=laneIndex (n+1) := by
    apply Fin.ext;unfold laneIndex Dispatch.index;simp only;omega
  have y : (if (laneIndex n).val=511 then !highPage n else highPage n)=highPage (n+1) := by
    unfold laneIndex Dispatch.index highPage
    simp only
    split <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  rw [x,y]

def Block38 (x : Tape) (v : Nat) := ∀j<38,x j=v.testBit j

variable {x : Tape} {v w : Nat} {i : Fin 512}

theorem partBits (p : part w i=v <<< 2) (j : Nat) (l : j<40) :
    w.testBit (40*i.val+j)=(decide (j≥2) && v.testBit (j-2)) := by
  have f := congrArg (fun t : Nat => t.testBit j) p
  simpa only [part,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    decide_eq_true l,Bool.true_and] using f

theorem restore (p : part w i=v <<< 2) (h : Block38 x v) : Wide w i x := by
  constructor
  · intro j l
    rw [partBits p _ (by omega)]
    match j with
    | 0 | 1 => rfl
    | j+2 => rw [Dispatch.pad,Nat.add_sub_cancel,h j (by omega),decide_eq_true (by omega : j+2≥2)];rfl
  · rw [partBits p 38 (by decide),h 36 (by decide)];rfl
  · rw [partBits p 39 (by decide),h 37 (by decide)];rfl

theorem extract (p : part w i=v <<< 2) (h : Wide w i x) : Block38 x v := by
  intro j l
  have e := partBits p (j+2) (by omega)
  rw [Nat.add_sub_cancel,decide_eq_true (by omega : j+2≥2),Bool.true_and] at e
  rw [←e]
  by_cases z : j<36
  · exact (h.low (j+2) (by omega)).symm
  rcases (by omega : j=36 ∨ j=37) with rfl|rfl
  · exact h.first.symm
  exact h.last.symm

theorem transfer {b : Bool} (h : Wide (board b) i x) (j : Nat) :
    Wide (runPage b j) i (fillTrace (stack j) x) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [show stack (j+1)=history++stack j from rfl,fill_append]
    exact ih.apply history

theorem register (k : Nat) : Block38 (side 3 true (64*k)) (entry k) := by
  induction k with
  | zero =>
    have e : ∀j : Fin 38,Visit.seed 3 true j=(entry 0).testBit j.val := by decide +kernel
    exact fun j l => e ⟨j,l⟩
  | succ k ih =>
    have h := transfer (restore (current k) ih) 64
    rw [pageCycle,add] at h
    rw [Nat.mul_succ]
    exact extract (progress k) h

end Three

end Rule30.Grid.Revisit.Visit
