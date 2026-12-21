import Rule30.ComplexityThirtyData

/-! The numeric pulse strings in the long-run certificates are exactly
the period-twelve clock traces used by the physical register. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 65536

namespace Thirty
open Horizon

theorem encodeBound (u : Trace) : encode u<4^u.length := by
  induction u with
  | nil => decide
  | cons q u ih =>
    rw [encode,List.length_cons,Nat.pow_succ]
    have := small q
    omega

theorem encodeAppend (u v : Trace) :
    encode (u++v)=encode u+4^u.length * encode v := by
  induction u with
  | nil => simp [encode]
  | cons q u ih =>
    rw [List.cons_append,encode,ih,encode,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (4^u.length) 4,Nat.mul_assoc]
    omega

theorem series (i : Nat) : ∃z : Nat, 4^(12*i)=1+(4^12-1)*z := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨1+4^12*z,?_⟩
    rw [Nat.mul_succ,Nat.pow_add,h]
    omega

theorem encodeStack (i : Nat) : encode (stack i).reverse=pulse i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g : (stack i).length=12*i := train_size i
    rw [stack,Twin.train,←show stack i=Twin.train history [] i from rfl,List.reverse_append,
      encodeAppend,List.length_reverse,g,ih]
    obtain ⟨z,h⟩ := series i
    rw [pulse,pulse,Nat.mul_succ,Nat.pow_add,h]
    generalize encode history.reverse = m
    rw [Nat.mul_comm m _,Nat.mul_comm m _,←Nat.add_mul]
    congr 1
    omega

theorem seen (x : Tape) (n i : Nat) :
    Seen x n (12*i) (pulse i) ↔ Distance x n i := by
  have h := exact_word (x:=x) (n:=n) (stack i).reverse
  rw [Future,List.length_reverse,encodeStack,stack,train_size,List.reverse_reverse] at h
  exact h

theorem fits (i : Nat) : pulse i < 4^(12*i) := by
  rw [←encodeStack,←show (stack i).reverse.length=12*i from by
    rw [List.length_reverse];exact train_size i]
  exact encodeBound _

end Thirty
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
