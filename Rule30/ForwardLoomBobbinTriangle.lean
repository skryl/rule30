import Rule30.ForwardLoomBobbinGrow

/-! A single Y with four trailing zeros writes ever longer strings
of Y records. Each of the three runs is followed by X, P or Z. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Triangle
open HiddenTile.Ivy.Fifo (Word line)
def seed := raised [true]
def base (m : Nat) := stamp seed (3*m+1)

theorem suffix (m : Nat) (r : Digit) :
    children (lanes [true] m r)=copies Y m ++ birth r := by
  simp only [lanes,List.flatMap_cons,List.flatMap_nil,List.append_nil,if_true]
  change children (List.replicate m 1++[r])=_
  induction m with
  | zero => simp [children,copies]
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,children,List.flatMap_cons,
        ←children,ih,copies,List.append_assoc]
    rfl

theorem sweep1 (m : Nat) : line source seed (base m)=copies Y m++X := by
  rw [base,stamp,produced,seed,growth]
  exact suffix m 2

theorem time2 (m : Nat) : stamp seed (3*m+2)=base m+5*(m+1) := by
  rw [stamp,←base,sweep1,List.length_append,copies.length]
  change base m+(5*m+5)=_
  rw [Nat.mul_succ]

theorem sweep2 (m : Nat) : line source seed (base m+5*(m+1))=copies Y m++P := by
  rw [←time2,stamp,produced,exact,seed,turns,stages]
  change children (send 4 (lanes [true] m 2)).ones=_
  rw [stage1]
  exact suffix m 0

theorem time3 (m : Nat) : stamp seed (3*m+3)=base m+10*(m+1) := by
  rw [stamp,time2,sweep2,List.length_append,copies.length]
  change base m+5*(m+1)+(5*m+5)=_
  omega

theorem sweep3 (m : Nat) : line source seed (base m+10*(m+1))=copies Y m++Z := by
  rw [←time3,stamp,produced,exact,seed,turns,turns,stages]
  change children (turn (send 4 (lanes [true] m 2))).ones=_
  rw [stage1]
  change children (send 4 (lanes [true] m 0)).ones=_
  rw [stage2]
  exact suffix m 4

theorem next (m : Nat) : base (m+1)=base m+15*(m+1) := by
  rw [base,Nat.mul_succ,stamp,time3,sweep3,List.length_append,copies.length]
  change base m+10*(m+1)+(5*m+5)=_
  omega

theorem clock (m : Nat) : base m%5=4 ∧ 9+m≤base m := by
  induction m with
  | zero => exact ⟨rfl,Nat.le_refl 9⟩
  | succ m ih => rw [next];omega

theorem index (m : Nat) : 2*base m=18+15*m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [next,show 15*(m+1)*(m+1+1)=15*m*(m+1)+30*(m+1) by
      rw [Nat.mul_succ 15, Nat.add_mul, Nat.mul_succ (15*m),
          Nat.mul_succ 15, Nat.mul_succ 15];omega]
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Triangle
