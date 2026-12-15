import Rule30.TwoBarringtonRank

/-!
Balanced disjunctions for the width-five compiler. Negate all
leaves, use a balanced conjunction tree, then negate the root.
This adds one depth unit per tree level plus two for negations.
-/
namespace Rule30.Two.Reach
open Pulse.Five

variable {α β : Type}

private def noneTrue (f : β → Formula α) : Nat → List β → Formula α
  | 0, [] => .neg .zero
  | 0, b::_ => .neg (f b)
  | k+1, bs => .both (noneTrue f k (bs.take (2^k))) (noneTrue f k (bs.drop (2^k)))

def someTrue (bs : List β) (f : β → Formula α) :=
  Formula.neg (noneTrue f (bs.length.log2+1) bs)

private theorem none_eval (v : α → Bool) (f : β → Formula α) (k : Nat)
    (bs : List β) (l : bs.length≤2^k) :
    Formula.eval v (noneTrue f k bs)=(!bs.any (fun b => Formula.eval v (f b))) := by
  induction k generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have e : bs=[] := by simp at l;exact l
      rw [e];simp [noneTrue,Formula.eval]
  | succ k ih =>
    rw [Nat.pow_succ] at l
    have e := List.any_append (xs:=bs.take (2^k)) (ys:=bs.drop (2^k))
      (f:=fun b => Formula.eval v (f b))
    rw [List.take_append_drop] at e
    rw [noneTrue,Formula.eval,ih _ (by rw [List.length_take];omega),
      ih _ (by rw [List.length_drop];omega),e,Bool.not_or]

theorem some_eval (v : α → Bool) (bs : List β) (f : β → Formula α) :
    Formula.eval v (someTrue bs f)=true ↔ ∃ b∈bs, Formula.eval v (f b)=true := by
  rw [someTrue,Formula.eval,none_eval _ _ _ _ (Nat.le_of_lt Nat.lt_log2_self),
    Bool.not_not,List.any_eq_true]

private theorem none_depth (f : β → Formula α) (d : Nat)
    (h : ∀ b, (f b).depth≤d) (k : Nat) (bs : List β) :
    (noneTrue f k bs).depth≤d+k+1 := by
  induction k generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [noneTrue,Formula.depth]
    | cons b bs => simp [noneTrue,Formula.depth,h b]
  | succ k ih =>
    rw [noneTrue,Formula.depth]
    have a := ih (bs.take (2^k))
    have b := ih (bs.drop (2^k))
    omega

theorem some_depth (bs : List β) (f : β → Formula α) (d : Nat)
    (h : ∀ b, (f b).depth≤d) : (someTrue bs f).depth≤d+bs.length.log2+3 := by
  rw [someTrue,Formula.depth]
  have e := none_depth f d h (bs.length.log2+1) bs
  omega

private theorem none_rank (f : β → Formula α) (d : Nat)
    (h : ∀ b, Barrington.rank (f b)≤d) (k : Nat) (bs : List β) :
    Barrington.rank (noneTrue f k bs)≤d+k := by
  induction k generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [noneTrue,Barrington.rank]
    | cons b bs => simp [noneTrue,Barrington.rank,h b]
  | succ k ih =>
    rw [noneTrue,Barrington.rank]
    have a := ih (bs.take (2^k))
    have b := ih (bs.drop (2^k))
    omega

theorem some_rank (bs : List β) (f : β → Formula α) (d : Nat)
    (h : ∀ b, Barrington.rank (f b)≤d) :
    Barrington.rank (someTrue bs f)≤d+bs.length.log2+1 := by
  rw [someTrue,Barrington.rank]
  have e := none_rank f d h (bs.length.log2+1) bs
  omega

end Rule30.Two.Reach
