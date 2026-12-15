import Rule30.TwoRayReply

/-!
Recover the preceding instruction row from the post-test row alone.
A triangular scan computes the missing predecessor cells east to west.
The one overwritten site has a known pre-test value. Even a choice of
the other output bit therefore costs none of the old data.
-/
namespace Rule30.Two.Ray.Field
open Ruler

def restore (z : Row) : Nat → Row
  | 0 => fun _ => false
  | n+1 =>
    let prior := restore z n
    let j := 14-(n:Int)
    let bit := if j=5 then false else z j ^^ frame prior 14 j
    fun i => if i=j then bit else prior i

theorem triangular {x y : Row} {j : Int} (top : ∀ i>j, x i=y i) (low : y j=false)
    (t : Nat) : (frame x t j ^^ frame y t j)=x j := by
  cases h : x j with
  | false =>
    have m : ∀ i≥j, x i=y i := by
      intro i a
      by_cases b : i=j
      · rw [b,h,low]
      exact top _ (by omega)
    rw [Ruler.same m _ _ (Int.le_refl _),Bool.xor_self]
  | true =>
    have d : Rightmost x y j := ⟨by rw [h,low];decide,top⟩
    exact (show ∀ a b : Bool, a≠b → (a ^^ b)=true by decide) _ _ (Ruler.front d t).1

variable {m : Nat} {s : Board} {p : Table m} {c : State m}

theorem Ready.restore (h : Ready s p c) (v : Bool) (n : Nat) (j : Int) :
    Field.restore (s.reply v).row n j=if 14-(n:Int)<j then s.row j else false := by
  induction n generalizing j with
  | zero =>
    rw [Field.restore]
    split
    · exact (h.empty _ (by omega)).symm
    rfl
  | succ n ih =>
    rw [Field.restore]
    dsimp only
    split
    · rename_i e
      subst j
      rw [if_pos (by omega : 14-↑(n+1:Nat)<14-(n:Int))]
      split
      · rename_i g
        rw [g,h.reserved]
      rename_i g
      have a : (s.reply v).row (14-n)=frame s.row 14 (14-n) := if_neg g
      rw [a]
      apply triangular
      · intro i b
        rw [ih,if_pos b]
      rw [ih,if_neg (by omega)]
    rw [ih]
    split <;> split <;> first | rfl | omega

def Board.prior (z : Board) : Board :=
  ⟨restore z.row (z.width-28+1),z.width-28⟩

theorem Ready.prior (h : Ready s p c) (v : Bool) : (s.reply v).prior=s := by
  have a : (s.reply v).width-28=s.width := Nat.add_sub_cancel _ _
  have b : Field.restore (s.reply v).row (s.width+1)=s.row := by
    funext j
    rw [h.restore]
    split
    · rfl
    obtain ⟨l,c,e⟩ := h.endAt
    exact (e.2 _ (by omega)).symm
  rw [Board.prior,a,b]

end Rule30.Two.Ray.Field
