import Rule30.CopperLoopLive

/-! The same clock stride three works for every writer depth. The
actual first generated launch occurs one tick after a full strip
return. At that date the other input has a zero-headed raw parse. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)

def setup (n : Nat) : Setup := ⟨count n,2^(2*n),Nat.two_pow_pos _⟩
def alt (n : Nat) := false::true::pairs (148+n)
def stampTime (n : Nat) (b : Bool) := elapsed program (input n b)
def epoch (n : Nat) := stampTime n false (count n)

theorem pairValue (r : Nat) : 3*body (pairs r)+4=4*2^(2*r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pairs,body,body,Nat.mul_succ,Nat.pow_add]
    simp only [Bool.toNat_true,Bool.toNat_false];omega

variable (n : Nat)

theorem initialAge : 3*age 0 (input n false)+1=7*2^count n := by
  have v := pairValue (writes n)
  rw [age,input,body,body,body,Queue.Binary.appended,sizePairs,
    show body (false::flag false)=1 from rfl,count,Nat.pow_add]
  simp only [Bool.toNat_true,Bool.toNat_false];omega

set_option exponentiation.threshold 512 in
theorem formula : span (setup n)=2^count n*(8*2^(2*writes n)) := by
  change 2^(count n+1)*2^300*2^(2*n)=_
  rw [←Nat.pow_add,←Nat.pow_add,show (8:Nat)=2^3 from rfl,←Nat.pow_add,←Nat.pow_add]
  congr 1
  unfold writes;omega

theorem exactAge :
    3*age (count n) (pairs (writes n))=span (setup n)+7*2^count n := by
  have z : 3*(2*body (pairs (writes n))+5)=8*2^(2*writes n)+7 := by
    have := pairValue (writes n);omega
  rw [age,Nat.mul_left_comm,z,Nat.mul_add,formula,Nat.mul_comm _ 7]

theorem timing : 3*epoch n=date (setup n) := by
  change 3*(age (count n) (current n false (count n)).tape-age 0 (input n false))=_
  rw [generated,show (first (flag false++pairs (writes n))).tape=pairs (writes n) from rfl,
    Nat.mul_sub,exactAge,date]
  have := initialAge n
  omega

theorem positiveAge : age 0 (input n false)+epoch n=age (count n) (pairs (writes n)) := by
  have h := timing n
  rw [date] at h
  have := initialAge n
  have z := exactAge n
  omega

theorem extraAge : age 0 (input n true)=age 0 (input n false)+2*2^count n := by
  have e : input n true=input n false++[false] := by simp [input,flag]
  rw [e,age,age,Queue.Binary.appended,sizeInput,show Bool.toNat false=0 from rfl,
    Nat.add_zero (count n),show body [false]=1 from rfl]
  omega

theorem negativeAge : age 0 (input n true)+epoch n=age (count n) (alt n) := by
  have d := positiveAge n
  have a : body (alt n)=body (pairs (writes n))+1 := by
    rw [show writes n=148+n+1 by unfold writes;omega,pairs,alt]
    simp [body,Bool.toNat];omega
  rw [extraAge,show age (count n) (alt n)=age (count n) (pairs (writes n))+2*2^count n by
    rw [age,age,a,show 2*(body (pairs (writes n))+1)+5=2*body (pairs (writes n))+5+2 by omega,
      Nat.mul_add _ _ 2,Nat.mul_comm _ 2]]
  omega

theorem later : epoch n<stampTime n true (count n) := by
  change epoch n<age (count n) (current n true (count n)).tape-age 0 (input n true)
  have e := positiveAge n
  have h : 0<body (pairs (writes n)) := by rw [abundant,pairs,body];omega
  have c : 2*body (pairs (writes n))+5+2<
      2*body (false::pairs (writes n))+5 := by rw [body];omega
  have g := Nat.mul_lt_mul_of_pos_left c (Nat.two_pow_pos (count n))
  rw [Nat.mul_add _ _ 2,Nat.mul_comm _ 2] at g
  rw [generated,show (first (flag true++pairs (writes n))).tape=false::pairs (writes n) from rfl,
    extraAge]
  rw [age,age] at e
  rw [age,age]
  omega

end Rule30.Copper.Loop
