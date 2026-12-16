import Rule30.DoubleRelayBobbinTrackTwo
import Rule30.ForwardLoomBobbinDispatchParity

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

/-! A pair of identical symbols always emits exactly one substitution.
A single true switches suppression, whereas 2m zeros write m zeros and
preserve it. The live suppression state is the cumulative XOR. -/

def pair (u : Word) : Word := u.flatMap fun b => [b,b]

theorem pair_walk (P : Word) (q : Bool) (u : Word) :
    (machine P).walk true q (pair u)=(q,u.flatMap (emit P)) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [pair,List.flatMap_cons,←pair,List.flatMap_cons]
    cases q <;> simp only [List.cons_append,List.nil_append,Weave.Machine.walk,
      machine,Bool.true_xor,Bool.false_xor,Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false] at *
    all_goals rw [ih]

theorem pair_thin (u : Word) :
    thin (pair u ++ [false])=u++[false] := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [pair,List.flatMap_cons,←pair,List.append_assoc]
    change b::thin (pair u ++ [false])=_
    rw [ih];rfl

theorem pair_length (u : Word) : (pair u).length=2*u.length := by
  induction u with
  | nil => rfl
  | cons b w ih =>
    rw [pair,List.flatMap_cons,←pair,List.length_append,ih,List.length_cons]
    simp;omega

theorem run_zero (P : Word) (q : Bool) (m : Nat) :
    (machine P).walk true q (Z (2*m))=(q,Z m) := by
  have h : Z (2*m)=pair (Z m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ,Nat.add_comm,Z_add,ih]
      change false::false::pair (Z m)=pair (List.replicate _ _)
      rw [List.replicate_succ]
      rfl
  rw [h,pair_walk]
  exact congrArg (Prod.mk q) (emit_zeros P m)

def cost (m : Nat) (b : Bool) := if b then m else 0

def code (m : Nat) (w : Word) := w.flatMap fun b => if b then [true] else Z (2*m)

def leaves (P : Word) (m : Nat) (q : Bool) (w : Word) :=
  ((machine P).walk true (!q) (code m w)).2

theorem channel (P : Word) (m : Nat) (h : P.length=2*m) (q : Bool) (w : Word) :
    (machine P).walk true (!q) (code m w)=(!(q ^^ parity w),leaves P m q w) ∧
    (leaves P m q w).length + cost m (q ^^ parity w) = m*w.length + cost m q := by
  unfold leaves
  induction w generalizing q with
  | nil => simp [code,Weave.Machine.walk,parity]
  | cons b w ih =>
    rw [code,List.flatMap_cons,←code,Weave.Machine.append,parity,List.length_cons,Nat.mul_succ]
    cases b
    · rw [if_neg (by decide),run_zero]
      have e := ih q
      simp only [Bool.false_xor,List.length_append,Z_length,Prod.mk.injEq] at *
      exact ⟨⟨congrArg Prod.fst e.1,trivial⟩,by omega⟩
    · have e := ih (!q)
      cases q <;> simp only [Weave.Machine.walk,machine,Bool.true_xor,Bool.false_xor,
        Bool.not_false,Bool.not_true,Bool.not_not,Bool.false_eq_true,ite_true,
        ite_false,List.append_nil,List.nil_append,List.length_append,Prod.mk.injEq,
        emit,cost] at *
      all_goals exact ⟨⟨congrArg Prod.fst e.1,trivial⟩,by omega⟩

end Rule30.ForwardLoom.B67.Parity
