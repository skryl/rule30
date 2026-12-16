import Rule30.CyclicScanHornRepairSource

/-! Each four-pop block lists the heads and the full unmasked appendant. A nick suppresses only one child. A deleted twin leaves the other child. -/
namespace Rule30.CyclicScan.HornRepair
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

open Key Mode Edit Test

def high : Word := [true,false,false,false]
def block (p : Nat) (s : Test) (j : Nat) : Word × Word :=
  ([head p s (4*j), head p s (4*j+1), head p s (4*j+2), head p s (4*j+3)],
    push p s (4*j) ++ push p s (4*j+1) ++ push p s (4*j+2) ++ push p s (4*j+3))

variable (p : Nat) (s : Test) (j : Nat)

theorem opening : block p s 0=(high,long) := by
  rcases s with (_|_)|(_|r) <;> simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

theorem waiting (h : 0<j) (g : j<date p) : block p s j=(zero,[]) := by
  unfold date at g
  rcases s with (_|_)|(_|r) <;> simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

theorem quietOdd (_g : date p≤j) (a : j%2=1) :
    block p (clean false) j=(zero,[]) := by
  simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

theorem quietEven (g : date p<j) (a : j%2=0) :
    block p (clean false) j=(high,long) := by
  unfold date at g
  simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

def launch : Test → Word
  | patch nick => chip
  | _ => flag

theorem launched (b : sourceBit s=true) : block p s (date p)=(high,launch s) := by
  rcases s with (_|_)|(_|r) <;> first | contradiction | simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

theorem passed (b : sourceBit s=true) : block p s (date p+1)=(zero,[]) := by
  rcases s with (_|_)|(_|r) <;> first | contradiction | simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

theorem nicked : block p (patch nick) (date p+2)=(chip,flag) := by
  simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

theorem lone (r : Nat) :
    block p (patch (skipTwin r)) (date p+2+r)=(flag,flag) := by
  simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

theorem twins (h : date p+2≤j) (b : sourceBit s=true)
    (c : s=patch nick → date p+2<j)
    (a : ∀r,s=patch (skipTwin r) → date p+2+r≠j) :
    block p s j=(flag,flag++flag) := by
  unfold date at *
  rcases s with (_|_)|(_|r)
  · contradiction
  · simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)
  · have := c rfl
    simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)
  have := a r rfl
  simp (disch := omega) only [block,head,push,revise,mode,standard,key,atPop,firstPop,date,
    if_pos,if_neg,true_or,or_true,and_true,true_and,ite_true,Bool.false_eq_true,ite_false] <;>
    first | rfl | ((repeat' split) <;> rfl)

end Rule30.CyclicScan.HornRepair
