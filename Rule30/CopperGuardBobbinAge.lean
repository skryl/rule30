import Rule30.CopperGuardBobbinRun

/-!
Five copies of X or Y are a literal 25-cell block. A common
prefix multiplies every difference of Binary ages by a fixed
power of 2^25, independently of the remaining tape.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open ForwardLoom.Bobbin.Logic (bit)
open Queue.Binary (appended)
open GuardThread (appendAge)

def digits (w : Word) := (blocks w).flatMap bit
def record (b : Bool) := (five b).flatMap bit
def Q := 2^25
def limit (m : Nat) := 2^(25*m+2)
def origin (n : Nat) := age 0 (load (zeros n))
def inc (w : Word) := 2*(body (digits w)-body (digits (zeros w.length)))

theorem recordSize (b : Bool) : (record b).length=25 := by cases b <;> rfl

theorem step (b : Bool) (w : Word) : digits (b::w)=record b++digits w := by
  rw [digits,blocks,List.flatMap_cons,List.flatMap_append];rfl

theorem bits (w : Word) : (digits w).length=25*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [step,List.length_append,recordSize,ih,List.length_cons];omega

theorem greater : body (record false)<body (record true) := by decide +kernel

theorem increase (w : Word) : body (digits (zeros w.length))≤body (digits w) ∧
    (body (digits (zeros w.length))=body (digits w) ↔ true∉w) := by
  induction w with
  | nil => exact ⟨Nat.le_refl _,iff_of_true rfl (by simp)⟩
  | cons b w ih =>
    rw [List.length_cons,show zeros (w.length+1)=false::zeros w.length
      from List.replicate_succ,step,step,appended,appended,recordSize,recordSize]
    have g := greater
    cases b
    · simp only [List.mem_cons,Bool.true_eq_false,false_or,←ih.2]
      omega
    exact ⟨by omega,iff_of_false (by omega) (by simp)⟩

theorem restricted (w : Word) : inc w≤limit w.length ∧ (inc w=0 ↔ true∉w) := by
  have g := increase w
  have v := (Queue.Binary.bounds (digits w)).2
  rw [bits] at v
  rw [inc,limit,show 25*w.length+2=25*w.length+1+1 by omega,
    Nat.pow_succ 2 (25*w.length+1),←g.2]
  omega

theorem decompose (a b : Nat) (w : Word) :
    input a b w=digits (zeros a)++digits w++
      (digits (zeros b)++(zeros 3).flatMap bit++[false]) := by
  simp only [input,load,records,pad,digits,blocks,List.flatMap_append,List.append_assoc]

theorem changed (a b : Nat) (w : Word) :
    age 0 (input a b w)=origin (span a b w.length)+Q^a*inc w := by
  have v : age 0 (input a b (zeros w.length))=origin (span a b w.length) := by
    rw [input,emptyRecords _ _ _ (noHigh _),show (zeros w.length).length=w.length by simp [zeros]];rfl
  have u := (increase w).1
  rw [←v,decompose,decompose]
  simp only [appendAge,bits,List.length_append,
    show (zeros w.length).length=w.length by simp [zeros],
    show (zeros a).length=a by simp [zeros],Nat.pow_succ 2 (25*a),Nat.mul_assoc]
  have f : body (digits (zeros w.length))+(body (digits w)-body (digits (zeros w.length)))=
      body (digits w) := Nat.add_sub_of_le u
  have c := congrArg (fun z => 2^(25*a)*(2*z)) f
  dsimp only at c
  rw [Nat.mul_add,Nat.mul_add] at c
  rw [Q,←Nat.pow_mul,inc]
  omega

end Rule30.Copper.GuardBobbin
