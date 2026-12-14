import Rule30.TwiceBatch

/-!
The higher digits of a binary subtraction need only one incoming
borrow during an entire cycle of the lower digits. This reduction
works for any split of an arbitrary infinite stream.
-/
namespace Rule30.Four
open Diamond (Digits number borrow difference)
open Twice (dec carry_step)

def drop (d : Digits) (k : Nat) : Digits := fun i => d (k+i)

def sub (d : Digits) : Nat → Digits
  | 0 => d
  | j+1 => dec (sub d j)

theorem below (d : Digits) (k : Nat) : number d k<2^k := by
  induction k with
  | zero => simp [number]
  | succ k ih =>
    rw [number,Nat.pow_succ]
    cases d k <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.mul_zero,Nat.mul_one] <;>
      omega

theorem empty (d : Digits) (k : Nat) :
    borrow d true k=true ↔ number d k=0 := by
  have a := Diamond.arithmetic d true k
  have b := below (difference d true) k
  cases eq : borrow d true k <;>
    simp only [eq,Bool.toNat_true,Bool.toNat_false,Nat.mul_zero,Nat.mul_one] at a <;> simp <;> omega

theorem split_borrow (d : Digits) (k i : Nat) :
    borrow d true (k+i)=(borrow d true k && borrow (drop d k) true i) := by
  induction i with
  | zero => simp [borrow,Diamond.eval]
  | succ i ih =>
    rw [← Nat.add_assoc,carry_step,ih,carry_step,drop,Twice.carry,Twice.carry]
    exact Bool.and_assoc _ _ _

theorem split_dec (d : Digits) (k : Nat) :
    drop (dec d) k=if borrow d true k then dec (drop d k) else drop d k := by
  funext i
  change (d (k+i) ^^ borrow d true (k+i))=_
  rw [split_borrow]
  cases borrow d true k <;> simp [dec,difference,drop]

theorem crossing (d : Digits) (k j : Nat) (h : j≤2^k) :
    number (sub d j) k+j=number d k+(if number d k<j then 2^k else 0) ∧
    drop (sub d j) k=(if number d k<j then dec (drop d k) else drop d k) := by
  induction j with
  | zero => simp [sub]
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have z : borrow (sub d j) true k=true ↔ number d k=j := by
      rw [empty]
      split at a <;> omega
    have e := Diamond.arithmetic (sub d j) true k
    change number (dec (sub d j)) k+1=number (sub d j) k+
      2^k*(borrow (sub d j) true k).toNat at e
    rw [sub,split_dec,b]
    by_cases eq : number d k=j
    · have c := z.mpr eq
      simp only [c,if_pos rfl,if_pos (show number d k<j+1 by omega),
        if_neg (show ¬number d k<j by omega)]
      rw [c,Bool.toNat_true,Nat.mul_one] at e
      rw [if_neg (show ¬number d k<j by omega)] at a
      exact ⟨by omega,rfl⟩
    have c : borrow (sub d j) true k=false := by
      cases u : borrow (sub d j) true k
      · rfl
      exact False.elim (eq (z.mp u))
    rw [c,Bool.toNat_false,Nat.mul_zero] at e
    by_cases lt : number d k<j
    · simp only [c,if_neg (by decide : ¬false=true),if_pos lt,
        if_pos (show number d k<j+1 by omega)] at a ⊢
      exact ⟨by omega,trivial⟩
    simp only [c,if_neg (by decide : ¬false=true),if_neg lt,
      if_neg (show ¬number d k<j+1 by omega)] at a ⊢
    exact ⟨by omega,trivial⟩

theorem high_bit (d : Digits) (k i j : Nat) (h : j≤2^k) :
    sub d j (k+i)=(d (k+i) ^^ (decide (number d k<j) && borrow (drop d k) true i)) := by
  have e := congrFun (crossing d k j h).2 i
  by_cases a : number d k<j
  · rw [if_pos a] at e
    rw [decide_eq_true a,Bool.true_and]
    exact e
  rw [if_neg a] at e
  rw [decide_eq_false a,Bool.false_and,Bool.xor_false]
  exact e

end Rule30.Four
