import Rule30.BobbinLogicReturnSubstBalanceWriter

/-!
To test a transfer from the mark at 0 or 2 to the two triples,
one can remove all shared flanks. The exterior histories and
width are unrestricted, provided both cases have the same two
boundary histories. The two interior histories may change.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
open Drift (Sends)
open Action (act below)
set_option Elab.async false

private theorem distinct {l u v w x : Tape} {i j : Digit}
    (a : l++u=i::w) (b : l++v=j::x) (h : i≠j) : l=[] := by
  cases l with
  | nil => rfl
  | cons d t =>
    rw [List.cons_append] at a b
    exact (h ((List.cons.inj a).1.symm.trans (List.cons.inj b).1)).elim

private theorem ends {l r u v : Tape}
    (a : l++u++r=[0,2,2]) (b : l++v++r=[2,2,0]) : l=[] ∧ r=[] := by
  have x := congrArg List.reverse a
  have y := congrArg List.reverse b
  rw [List.reverse_append] at x y
  have z : r.reverse=[] := distinct
    (show _=[2,2,0] from x) (show _=[0,2,2] from y) (by decide)
  rw [List.append_assoc] at a b
  exact ⟨distinct a b (by decide),by simpa using congrArg List.reverse z⟩

theorem cut {p q l r : Tape}
    (f : Sends p (l++[0]++r) q [0,2,2])
    (g : Sends p (l++[2]++r) q [2,2,0]) :
    ∃s t,s.length=p.length ∧ Sends s [0] t [0,2,2] ∧ Sends s [2] t [2,2,0] := by
  obtain ⟨i,a⟩ := f
  obtain ⟨j,b⟩ := g
  have e := i.trans j.symm
  rw [Action.append,Action.append _ r] at e
  have h := Stack.Countdown.cancel e
  rw [Action.below.product,Action.below.product l [0]] at a
  rw [Action.below.product,Action.below.product l [2],←h] at b
  obtain ⟨x,y⟩ := ends a b
  rw [x,y,List.nil_append,List.append_nil] at a b
  rw [Action.append,Action.append l [2]] at h
  exact ⟨act l p,_,Action.length _ _,⟨h,a⟩,⟨rfl,b⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp.Balance
