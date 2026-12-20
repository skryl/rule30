import Rule30.BobbinLogicReturnSubstFlow

/-! A fifth finite difference vanishes on each five-way cursor.
Consequently the rigidity of the path sums extends to arbitrarily
long phase histories, including two independent histories at once. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {a b : Tape} {u v : Word} {n m : Nat} {f : Weight Digit}

private def second (x y z : Digit) := x-y-(y-z)
private def fourth (x y z w d : Digit) :=
  second (second x y z) (second y z w) (second z w d)

set_option maxHeartbeats 6000000 in
private theorem cyclic :
    ∀x y z w d : Digit,fourth x y z w d=fourth y z w d x := by
  decide +kernel

theorem nilpotent (n m : Nat) (f : Weight Digit) :
    Trivial (n+1) m (diff (diff (diff (diff (diff f))))) := by
  intro p q l _ i
  obtain ⟨t,d,rfl,_⟩ := Action.split l
  have k (d : Digit) : d+1+1+1+1+1=d := by decide +revert
  simp only [diff.last,k]
  let r := fun x => f (t ++ [x]) q i
  have e := cyclic (r d) (r (d+1+1+1+1)) (r (d+1+1+1)) (r (d+1+1)) (r (d+1))
  exact (show ∀x y : Digit,x=y → x-y=0 by decide) _ _ e

theorem Rigid.step (h : Rigid a b u v n m) : Rigid a b u v (n+1) m := by
  intro f z
  exact h.lift z (h.lift z.next (h.lift z.next.next
    (h.lift z.next.next.next (h.lift z.next.next.next.next (nilpotent n m f)))))

theorem rigid (h : Separates u v) (a b : Tape) (n m : Nat) : Rigid a b u v n m := by
  induction n with
  | zero =>
    induction m with
    | zero => exact Rigid.start h _ _
    | succ m ih => exact ih.swap.step.swap
  | succ n ih => exact ih.step

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
