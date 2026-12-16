import Rule30.ForwardLoomBobbinCompare

/-! Every deterministic reader for exhaustion has infinitely many
distinct states, even reading X/Y choices with one trailing zero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Depth
open HiddenTile.Ivy.Fifo (Word)

theorem separate {α : Type} (step : α → Bool → α) (q : α) (accept : α → Prop)
    (a b : Nat → Word)
    (correct : ∀i j,accept ((a i++b j).foldl step q) ↔ i=j) :
    ∀i j,(a i).foldl step q=(a j).foldl step q → i=j := by
  intro i j h
  have e := (correct j j).mpr rfl
  apply (correct i j).mp
  rw [List.foldl_append,h,←List.foldl_append]
  exact e

theorem unbounded {α : Type} (step : α → Bool → α) (q : α) (accept : α → Prop)
    (ok : ∀u,accept (u.foldl step q) ↔ stops u) :
    ∀i j,(blocks (tree (2*i))).foldl step q=(blocks (tree (2*j))).foldl step q → i=j := by
  apply separate step q accept (fun i=>blocks (tree (2*i))) (fun j=>blocks (tree (2*j)))
  intro i j
  rw [ok,eqRaw]

theorem unboundedBits {α : Type} (step : α → Bool → α) (q : α) (accept : α → Prop)
    (ok : ∀u,accept (u.foldl step q) ↔ stops (load u)) :
    ∀i j,(bitPrefix i).foldl step q=(bitPrefix j).foldl step q → i=j := by
  apply separate step q accept bitPrefix bitSuffix
  intro i j
  rw [ok,eqBits]

theorem infinite (n : Nat) (f : Nat → Fin n) : ¬∀i j,f i=f j → i=j := by
  induction n with
  | zero => exact Fin.elim0 (f 0)
  | succ n ih =>
    intro a
    have h (i : Nat) : (f (i+1)).val≠(f 0).val := by
      intro e
      have := a _ _ (Fin.ext e)
      omega
    let g : Nat → Fin n := fun i =>
      ⟨if (f (i+1)).val<(f 0).val then (f (i+1)).val else (f (i+1)).val-1,
        by have := h i;split <;> omega⟩
    apply ih g
    intro i j e
    have b := congrArg Fin.val e
    have c := h i
    have d := h j
    have r : f (i+1)=f (j+1) := by
      apply Fin.ext
      unfold g at b
      dsimp only at b
      split at b <;> split at b <;> omega
    exact Nat.succ.inj (a _ _ r)

theorem nonregular (n : Nat) (step : Fin n → Bool → Fin n) (q : Fin n)
    (accept : Fin n → Prop) : ¬∀u,accept (u.foldl step q) ↔ stops (load u) :=
  fun h=>infinite n _ (unboundedBits step q accept h)

theorem nonregularRaw (n : Nat) (step : Fin n → Bool → Fin n) (q : Fin n)
    (accept : Fin n → Prop) : ¬∀u,accept (u.foldl step q) ↔ stops u :=
  fun h=>infinite n _ (unbounded step q accept h)

end Rule30.ForwardLoom.Bobbin.Fifo.Depth
