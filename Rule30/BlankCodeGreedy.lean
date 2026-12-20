import Rule30.BlankCodeUneven

/-!
A greedy recognizer suffices. Outside copies skip low cells.
A high cell at a cut must begin an exact copy. Stop after N
letters, allowing an incomplete copy at the right end.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

def greedy (f : Nat → Bool) (m N : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | u+1,i =>
    if i<N then
      if f i then
        decide (∀j : Fin m, i+j.val<N → f (i+j.val)=f j.val) && greedy f m N u (i+m)
      else greedy f m N u (i+1)
    else true

theorem Copies.greedy (q : Copies m x b S) {f : Nat → Bool}
    (p : 0<m) (edge : Edge x b) (g : ∀j : Nat,j<n → f j=x (b+↑j)) (u i : Nat) (c : Cut m S ↑i) :
    BlankCode.greedy f m n u i=true := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [BlankCode.greedy]
    split
    next l =>
      rw [g _ l]
      split
      next on =>
        have s : S ↑i := by
          apply Classical.byContradiction
          intro e
          rw [q.blank c e] at on
          contradiction
        rw [Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨fun j h => ?_,ih _ (by rw [Int.natCast_add];exact q.stop s)⟩
        rw [g _ h,g _ (by omega),Int.natCast_add,←Int.add_assoc,
          q.matchAt _ s _ (by omega) (by omega),Bool.true_and]
      next off =>
        apply ih
        rw [Int.natCast_add,Int.natCast_one]
        apply c.next
        intro s
        have e := q.matchAt _ s 0 (by omega) (by omega)
        simp only [Int.add_zero,Bool.true_and] at e
        exact off (e.trans edge.1)
    next => rfl

end Rule30.BlankCode
