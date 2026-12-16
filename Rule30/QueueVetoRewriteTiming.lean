import Rule30.QueueVetoRewriteSource

/-! The date is calculated directly from the initial length,
independently of the leading symbol. It equals the actual K-th
launch on the active branch. Clock step size is two. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (b : Bool) (n : Nat)

def time := elapsed program (input b n)
def ticks := 2^(count n+1)*(body (payload n)+1)+1
def date := 2*ticks n
def rank := count n+1
def stride := 2*2^rank n

private theorem many (m : Nat) :
    body (copies twins m++[false])+2=3*2^(2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [copies,List.append_assoc,Queue.Binary.appended,show body twins=6 from rfl,
      show twins.length=2 from rfl,Nat.mul_succ,Nat.pow_add]
    omega

theorem pricing : age 0 (input b n)+1=3*2^(count n)+2*b.toNat := by
  have a := many (n+2)
  rw [age,input,body,count,Nat.pow_add]
  omega

theorem cost : time false n (count n)=ticks n := by
  have a := pricing false n
  change age (count n) (current false n (count n)).tape-age 0 (input false n)=_
  rw [generated,show (first (output false n)).tape=payload n from rfl,
    age,ticks,Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_add,
    Nat.mul_add,Nat.mul_left_comm (2^count n) 2]
  simp only [Bool.toNat_false,Nat.mul_one] at *
  omega

theorem later : ticks n<time true n (count n) := by
  have a := pricing true n
  change ticks n<age (count n) (current true n (count n)).tape-age 0 (input true n)
  rw [generated,show (first (output true n)).tape=token++payload n from rfl,
    age,Queue.Binary.appended,show body token=12 from rfl,show token.length=3 from rfl,
    ticks,Nat.pow_succ',Nat.mul_assoc 2]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  rw [Nat.mul_left_comm (2^count n) 2 (2^3*_),
    Nat.mul_left_comm (2^count n) (2^3) (body (payload n))]
  have h : 0<2^count n := Nat.two_pow_pos _
  simp only [Bool.toNat_true] at a
  omega

theorem budget : stride n*6696 ≤ date n := by
  have h : 6696≤body (payload n)+1 := by
    rw [payload,copies,copies,Queue.Binary.appended,
      Queue.Binary.appended,show body pair=103 from rfl,show pair.length=6 from rfl]
    omega
  rw [date,ticks,Nat.mul_add 2 _ 1,←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left (stride n) h) (Nat.le_add_right _ _)

end Rule30.QueueVeto.Rewrite
