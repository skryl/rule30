import Rule30.ForwardLoomBobbinCubicClock

/-! Pay a larger weight for a 0 than for a 1 or a 2. Every two-sweep wrapper then multiplies the passive cost by at most 5/2, including its long code for zero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000
set_option Elab.async false

def pay (r : Digit) : Nat := [5,1,2,5,5][r.val]!
def cost (u : Tape) := (u.map pay).sum
def total (b : Box) := cost b.left+cost b.right

theorem add (u v : Tape) : cost (u++v)=cost u+cost v := by
  induction u with
  | nil => simp [cost]
  | cons r u ih =>
    unfold cost at *
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem length_le (u : Tape) : u.length≤cost u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons r u ih =>
    have h : ∀i : Digit,1≤pay i := by decide +kernel
    rw [List.length_cons,show r::u=[r]++u from rfl,add,show cost [r]=pay r by simp [cost]]
    have := h r
    omega

theorem expand (u : Tape) : 2*cost (code u)≤5*cost u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons r u ih =>
    have h : ∀i : Digit,2*cost (pack i)≤5*cost [i] := by decide +kernel
    rw [code,List.flatMap_cons,←code,add,show cost (r::u)=cost [r]+cost u from add [r] u]
    have := h r
    omega

theorem layer (l r : Tape) : 2*total (wrap l r)≤5*(cost l+cost r)+10 := by
  change 2*(cost (code l++[1,1,1])+cost ([1,1]++code r))≤_
  rw [add,add,show cost [1,1,1]=3 by rfl,show cost [1,1]=2 by rfl]
  have a := expand l
  have b := expand r
  omega

theorem control (b : Box) (i : Nat) : cost (load b i)=total b+25+5*i := by
  have z : cost (zeros i)=5*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [zeros,List.replicate_succ,←zeros,show 0::zeros i=[0]++zeros i from rfl,
        add,show cost [0]=5 by rfl,ih,Nat.mul_succ,Nat.add_comm]
  rw [load,middle,add,add,add,add,z,total,show cost [3]=5 by rfl,
    show cost [3,3,3,3]=20 by rfl]
  omega

theorem double (a b : Box) :
    2*total (merge a b)≤5*(2*total a+total b)+385 := by
  have h := layer (load a 1++b.left) (b.right++load a 4)
  rw [add,add,control,control,←Nat.add_assoc, Nat.add_assoc _ (cost b.left) (cost b.right)] at h
  unfold merge
  change _≤5*(2*total a+(cost b.left+cost b.right))+385
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
