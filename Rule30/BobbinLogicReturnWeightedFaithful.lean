import Rule30.BobbinLogicReturnWeightedPop

/-! At a fixed stack depth the population remembers the complete
sequence of ternary sums and the independent count under the stack.
Conversely, the order of a 01 versus 10 pair cannot be recovered. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Pair
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def symbols : Word → Word → List Tail.Trio.Site
  | a::x,b::y => sum a b :: symbols x y
  | _,_ => []

theorem single (a b c d : Bool) (n m : Nat) :
    push a b n=push c d m ↔ sum a b=sum c d ∧ n=m := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [push,low,high,sum] <;> omega

theorem faithful {x y u v : Word} (h : x.length=y.length)
    (g : x.length=u.length) (e : u.length=v.length) (n m : Nat) :
    count x y n=count u v m ↔ symbols x y=symbols u v ∧ n=m := by
  induction x generalizing y u v with
  | nil =>
    have a : y=[] := List.eq_nil_of_length_eq_zero h.symm
    have b : u=[] := List.eq_nil_of_length_eq_zero g.symm
    have c : v=[] := List.eq_nil_of_length_eq_zero (e.symm.trans g.symm)
    simp [a,b,c,count,symbols]
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      cases u with
      | nil => contradiction
      | cons c u =>
        cases v with
        | nil => contradiction
        | cons d v =>
          simp only [List.length_cons,Nat.succ.injEq] at h g e
          rw [count,count,single,symbols,symbols,List.cons.injEq,ih h g e,and_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Pair
