import Rule30.CyclicScanBobbinCircuitUniversal

/-! Exact source bit costs, including all copied subformulas, neutral delays, signal rerouting and trailing cursor adjustment. The counts do not depend on the assignment. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {ι : Type}

def span : Nat → Nat
  | 0 => 1
  | n+1 => 5*span n+1

theorem spanFormula (n : Nat) : 4*span n+1=5^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [span,Nat.pow_succ,←ih];omega

theorem advanceLift (n : Nat) (u : Tape) : lift (n+1) u=lift n (u.flatMap earlier) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lift,ih,←lift]

theorem distribute (n : Nat) (u v : Tape) : lift n (u++v)=lift n u++lift n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lift,ih,List.flatMap_append,←lift,←lift]

theorem width (n : Nat) :
    (lift n [0]).length=1 ∧ (lift n [1]).length=1 ∧
    (lift n [2]).length=1 ∧ (lift n [3]).length=span n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [advanceLift,advanceLift,advanceLift,advanceLift]
    refine ⟨ih.1,ih.2.2.1,ih.2.1,?_⟩
    change (lift n ([3]++[3]++[3]++[0]++[3]++[3])).length=span (n+1)
    simp only [distribute,List.length_append,ih.1,ih.2.2.2,span]
    omega

theorem widthOf (n m : Nat) : (lift n (List.replicate m 3)).length=m*span n := by
  induction m with
  | zero =>
    have h : lift n []=[] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [lift,ih,List.flatMap_nil]
    rw [List.replicate_zero,h,Nat.zero_mul];rfl
  | succ m ih =>
    rw [List.replicate_succ',distribute,List.length_append,ih,(width n).2.2.2,Nat.succ_mul]

theorem fixedSize (n : Nat) (u : Tape) :
    (fixed (ι:=ι) n u).length=(lift n u).length := List.length_map _

theorem wireSize (n : Nat) (p : Input ι) : (signal n p).length=span n := by
  rw [signal,onWire,List.length_map,(width n).2.2.2]

set_option maxHeartbeats 2000000

theorem Gate.cost (g : Gate) (n : Nat) (x y : Board ι) :
    (g.install n x y).length=match g with
      | both => 15+5*span n+15*x.length+5*y.length
      | neither => 15+10*span n+20*x.length+10*y.length := by
  cases g <;>
    simp only [install,plan,List.flatMap_cons,Slot.connect,List.flatMap_nil,
      List.length_append,List.length_nil,fixedSize,(width n).1,(width n).2.1,
      (width n).2.2.2] <;> omega

def Formula.cost : Nat → Formula ι → Nat
  | n,.input _ => span (3*n)
  | 0,.node _ _ _ => 0
  | n+1,.node .both a b => 15+5*span (3*n)+15*a.cost n+5*b.cost n
  | n+1,.node .neither a b => 15+10*span (3*n)+20*a.cost n+10*b.cost n

theorem Formula.length (n : Nat) (g : Formula ι) : (g.layout n).length=g.cost n := by
  induction g generalizing n with
  | input p => rw [layout,cost,wireSize]
  | node g a b ia ib =>
    cases n with
    | zero => rfl
    | succ n => cases g <;> rw [layout,Gate.cost,ia,ib,cost]

theorem routeCost (n : Nat) (r : Digit) (x : Board ι) :
    (route n r x).length=15+5*span n+20*x.length+5*span (n+2) := by
  rw [route,List.length_append,List.length_append,Gate.cost,fixedSize,fixedSize,
    shell,close,widthOf,widthOf]
  dsimp only
  generalize span (n+2)=m
  have h : (r.val+2)%5*m+(5-(r.val+2)%5)*m=5*m := by
    rw [←Nat.add_mul,Nat.add_sub_of_le (by omega)]
  omega

def cost (n : Nat) : Program ι → Nat
  | [] => 0
  | g::gs => 15+5*span (3*n)+20*g.cost n+5*span (3*n+2)+cost n gs

theorem rowsCost (n : Nat) (r : Digit) (gs : Program ι) : (rows n r gs).length=cost n gs := by
  induction gs generalizing r with
  | nil => rfl
  | cons g gs ih => rw [rows,List.length_append,routeCost,Formula.length,ih,cost]

theorem length (σ : ι → Bool) (gs : Program ι) :
    (seed σ gs).length=5*(cost (depth gs) gs+(gs.length%5)*span (3*depth gs+2)) := by
  rw [rawLength,compile,code,List.length_append,rowsCost,fixedSize,widthOf]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
