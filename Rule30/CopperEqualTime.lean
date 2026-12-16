import Rule30.CopperEqualLive

/-! For equal lengths K, the guard comes at 2^(2K) minus one
physical ticks on the active branch. The quiet branch passes
command K later despite beginning only four age units ahead. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass

open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs writes abundant snoc sizePairs flag)
open Pad (program first second)

def setup (n : Nat) : Setup := ⟨count n,2^(2*n),Nat.two_pow_pos _⟩
def strobe (n : Nat) (b : Bool) := elapsed program (input n b)
def epoch (n : Nat) := strobe n false (count n)

variable (n : Nat)

theorem initialAge : 3*age 0 (input n false)=7*2^count n+1 := by
  have v := Loop.pairValue (writes n)
  rw [age,input,body,body,Queue.Binary.appended,sizePairs,
    show body [false]=1 from rfl,count,Nat.pow_add]
  simp only [Bool.toNat_false];omega

set_option exponentiation.threshold 512 in
theorem formula : Loop.span (setup n)=2^count n*(8*2^(2*writes n)) := by
  change 2^(count n+1)*2^300*2^(2*n)=_
  rw [←Nat.pow_add,←Nat.pow_add,show (8:Nat)=2^3 from rfl,←Nat.pow_add,←Nat.pow_add]
  congr 1
  unfold writes;omega

theorem dateFormula : date (setup n)+1=2^(2*count n) := by
  rw [full,formula,show (8:Nat)=2^3 from rfl,←Nat.pow_add,←Nat.pow_add]
  rw [show count n+(3+2*writes n)=2*count n by unfold count;omega]

theorem exactAge :
    3*age (count n) (pairs (writes n))=Loop.span (setup n)+7*2^count n := by
  have z : 3*(2*body (pairs (writes n))+5)=8*2^(2*writes n)+7 := by
    have := Loop.pairValue (writes n);omega
  rw [age,Nat.mul_left_comm,z,Nat.mul_add,formula,Nat.mul_comm _ 7]

theorem timing : 3*epoch n=date (setup n) := by
  change 3*(age (count n) (current n false (count n)).tape-age 0 (input n false))=_
  rw [generated,show (second (flag false++pairs (writes n))).tape=pairs (writes n) from rfl,
    Nat.mul_sub,exactAge,date]
  have := initialAge n
  omega

theorem positiveAge : age 0 (input n false)+epoch n=age (count n) (pairs (writes n)) := by
  have h := timing n
  have u := full (setup n)
  have := initialAge n
  have z := exactAge n
  omega

theorem extraAge : age 0 (input n true)=age 0 (input n false)+4 := by
  rw [age,age,input,input]
  simp [body,Bool.toNat];omega

theorem later : epoch n<strobe n true (count n) := by
  change epoch n<age (count n) (current n true (count n)).tape-age 0 (input n true)
  have e := positiveAge n
  have h : 4≤2^count n := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) (show 2≤count n by unfold count;omega)
  have c : 2*body (pairs (writes n))+5+2≤
      2*body (false::pairs (writes n))+5 := by rw [body];omega
  have g := Nat.mul_le_mul_left (2^count n) c
  rw [Nat.mul_add _ _ 2,Nat.mul_comm _ 2] at g
  rw [generated,show (second (flag true++pairs (writes n))).tape=false::pairs (writes n) from rfl,
    extraAge]
  rw [age,age] at e
  rw [age,age]
  omega

end Rule30.Copper.Equal
