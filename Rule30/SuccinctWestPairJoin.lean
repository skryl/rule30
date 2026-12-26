import Rule30.SuccinctWestPairBlock

/-! Composition of slots in the binary repetition grammar. The input
sequence is in order of arrival, so the first part is laid on the right. -/
namespace Rule30.Succinct.West.Wave.Pair
set_option Elab.async false
set_option maxHeartbeats 2700000
attribute [local irreducible] Rule30.run

def Holds (w : Word) (a : Inputs) :=
  w.width=8576*a.length ∧
    ∀k i,boundary (k+a.length)≤i → i<boundary k →
      w.bit (i-boundary (k+a.length)).toNat=lay k a i

theorem split (k : Nat) (a b : Inputs) (i : Int) :
    lay k (a++b) i=if i<boundary (k+a.length) then lay (k+a.length) b i else lay k a i := by
  induction a generalizing k with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    split
    · rfl
    · rw [lay,future _ _ _ (by unfold boundary at *;omega)]
  | cons p a ih =>
    rcases p with ⟨u,v⟩
    rw [List.cons_append,lay,put,ih,lay,put,List.length_cons,
      show k+(a.length+1)=k+1+a.length by omega]
    by_cases z : i<boundary (k+1+a.length)
    · have q : i<left k := by unfold boundary left date at *;omega
      rw [if_pos z,if_pos z,if_neg (by omega),if_neg (by omega)]
    rw [if_neg z,if_neg z]

theorem widthAt (k n : Nat) : boundary (k+n)=boundary k-↑(8576*n:Nat) := by
  unfold boundary left date
  omega

theorem empty : Holds (.lit []) [] := by
  refine ⟨rfl,?_⟩
  intro k i l a
  rw [List.length_nil,Nat.add_zero] at l
  omega

theorem single (u v : Bool) : Holds (tile u v) [(u,v)] := by
  refine ⟨width u v,?_⟩
  intro k i l a
  rw [List.length_singleton,widthAt,boundary] at l ⊢
  unfold boundary at a
  have e := align k ↑(i-(left k+8576-↑(8576*1:Nat))).toNat
  rw [show left k+↑(i-(left k+8576-↑(8576*1:Nat))).toNat=i by omega] at e
  rw [bitAt _ _ _ (by omega),sample,lay,put,lay,e]
  repeat' first | rfl | omega | split

variable {w z : Word} {a b : Inputs}

theorem Holds.join (h : Holds w a) (g : Holds z b) : Holds (.join z w) (a++b) := by
  constructor
  · rw [Word.width,h.1,g.1,List.length_append];omega
  intro k i l r
  rw [List.length_append,←Nat.add_assoc] at l ⊢
  rw [split,Word.bit,Word.lookup,g.1]
  by_cases e : i<boundary (k+a.length)
  · rw [if_pos e,if_pos (by rw [widthAt (k+a.length) b.length] at l ⊢;omega)]
    exact g.2 (k+a.length) i l e
  rw [if_neg e,if_neg (by rw [widthAt (k+a.length) b.length];omega),
    show (i-boundary (k+a.length+b.length)).toNat-8576*b.length=
      (i-boundary (k+a.length)).toNat by rw [widthAt (k+a.length) b.length];omega]
  exact h.2 k i (by omega) r

end Rule30.Succinct.West.Wave.Pair
