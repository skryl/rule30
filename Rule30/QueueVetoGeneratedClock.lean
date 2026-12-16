import Rule30.QueueVetoGeneratedSource

/-! The active date is the exact elapsed time of the first
generation. The surviving computation reaches the same command
strictly later. Both read the same physical rule table. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat)

def time := elapsed program (input b n)
def sender := clock (count n) b (age 0 (input b n))

private theorem emptyBody (m : Nat) : body (List.replicate m false)+1=2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,body,Nat.pow_succ]
    simp only [Bool.toNat_false]
    omega

theorem pricing : age 0 (input b n)=3*2^(count n)+7+2*b.toNat := by
  have u : body (zeros n)+1=2^(3*n) := emptyBody _
  rw [age,Nat.pow_zero,Nat.one_mul,input,body,body,Queue.Binary.appended,zeros,
    List.length_replicate,show body [true]=2 from rfl,show true.toNat=1 from rfl,
    count,Nat.pow_add]
  unfold zeros at u
  omega

set_option exponentiation.threshold 512

theorem cost : time false n (count n)=date (count n) := by
  have u : body (zeros 100)+1=2^300 := emptyBody _
  change age (count n) (current false n (count n)).tape-age 0 (input false n)=_
  rw [generated,pricing,show (first (output false)).tape=zeros 100 from rfl,
    age,show 2*body (zeros 100)+5=2*2^300+3 by omega,
    Nat.mul_add,Nat.mul_left_comm (2^count n) 2,Nat.mul_comm (2^count n) 3,
    date,span,rank,show 2^(count n+1)=2*2^count n by exact Nat.pow_succ',Nat.mul_assoc 2]
  simp only [Bool.toNat_false]
  omega

theorem later : date (count n)<time true n (count n) := by
  have u : body (zeros 100)+1=2^300 := emptyBody _
  have v : body (output true)=8*2^300 := by
    rw [show output true=token++zeros 100 from rfl,Queue.Binary.appended,
      show body token=8 from rfl,show token.length=3 from rfl]
    omega
  change date (count n)<age (count n) (current true n (count n)).tape-age 0 (input true n)
  rw [generated,pricing,show (first (output true)).tape=output true from rfl,
    age,v,Nat.mul_add,Nat.mul_left_comm (2^count n) 2,Nat.mul_left_comm (2^count n) 8,
    date,span,rank,show 2^(count n+1)=2*2^count n by exact Nat.pow_succ',Nat.mul_assoc 2]
  have j : 0<2^count n*2^300 := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  simp only [show true.toNat=1 from rfl]
  omega

set_option maxRecDepth 4096 in
theorem loaded : Queue.Binary.Loaded (sender b n) program := by
  have a : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      decide (i.val=0))=Queue.Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  change start (count n) b (roof (count n)+↑i.val)=_
  by_cases e : i.val=0
  · rw [e,Int.natCast_zero,Int.add_zero,top]
    rfl
  rw [support _ _ _ (by omega),decide_eq_false e]

set_option maxRecDepth 4096 in
theorem advance (i : Nat) (h : live program (input b n) (i+1)) :
    let c := sender b n
    let u := time b n i
    let s := current b n i
    Queue.Binary.State c s u ∧ Queue.Binary.parse c 303 (c.row u) i s.tape=true ∧
    ∃ j,0<j ∧ (∀ d,Queue.Binary.Move c [3,300,0] (c.row u) d ↔ d=j) ∧
      u+j=time b n (i+1) ∧ Queue.Binary.State c (CTS.next s) (u+j) :=
  Queue.Binary.move (loaded b n) rfl h

end Rule30.QueueVeto.Generated
