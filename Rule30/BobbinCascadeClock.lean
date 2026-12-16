import Rule30.BobbinCascadeValid

namespace Rule30.ForwardLoom.Bobbin.Fifo.Cascade
open Action (act below)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

/-- The observed state after processing i consecutive copies of a
single residue word. Other queue contents need not be encoded. -/
def cursor (p u : Tape) (i : Nat) := act (Action.rep u i) p

theorem nextCursor (p u : Tape) (i : Nat) :
    cursor p u (i+1)=act u (cursor p u i) := by
  rw [cursor,Action.rep.back,Action.append,cursor]

theorem visit (p u v : Tape) (i : Nat) :
    (run ⟨p,Action.rep u i++v⟩ (Action.rep u i).length).phases=cursor p u i := by
  rw [batch]
  rfl

theorem returns (p u : Tape) : cursor p u (5^p.length)=cursor p u 0 := by
  rw [cursor,cursor,Action.order _ _ _ rfl,Action.rep,Action.none]

theorem odd (n : Nat) : 5^n%2=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- Any observation based only on those cursors has the same limitation.
The encoded word must be literally identical on every visit tested. -/
theorem noParity (p u : Tape) (decode : Tape → Nat) :
    ¬∀i≤5^p.length,decode (cursor p u i)%2=i%2 := by
  intro h
  have a := h 0 (Nat.zero_le _)
  have b := h _ (Nat.le_refl _)
  rw [returns,odd,a] at b
  contradiction

theorem noEight (p u : Tape) (decode : Tape → Nat) :
    ¬∀i≤5^p.length,decode (cursor p u i)=i%8 := by
  intro h
  apply noParity p u decode
  intro i l
  rw [h i l,Nat.mod_mod_of_dvd _ (by decide : 2∣8)]

end Rule30.ForwardLoom.Bobbin.Fifo.Cascade
