import Rule30.ForwardLoomBooksLedger

/-! The active weights vary with delimiter locations. The number
of tests, turns and threshold depend only on total length. -/
namespace Rule30.ForwardLoom.Books
open SparseTag (Line)
open Weave (Script trials)
open Scale (flips)

theorem counts {m a : Nat} (l : a≤m) (xs : Line) :
    trials (main m a xs)=4*total m xs.length ∧ trials (pad xs)=0 ∧
      flips (main m a xs)+flips (pad xs)=xs.length := by
  induction xs generalizing m a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b xs ih =>
    rw [List.length_cons,total]
    cases b with
    | none =>
      have h := ih (by omega : m≤2*m)
      rw [main,(extent (Nat.le_refl m) ..).1,(extent (Nat.le_refl m) ..).2,pad,trials,flips]
      all_goals first | omega | simp
    | some b =>
      have h := ih (by omega : a≤2*m)
      cases b
      · rw [main,(extent l ..).1,(extent l ..).2,pad,trials,flips]
        omega
      rw [main,(extent l ..).1,(extent l ..).2,pad,trials,flips]
      all_goals first | omega | simp

theorem shape (xs : Line) :
    trials (word xs)=4*total 2 xs.length+1 ∧ flips (word xs)=xs.length := by
  have f (u v : Script) : trials (u++v)=trials u+trials v ∧
      flips (u++v)=flips u+flips v := by
    induction u with
    | nil => simp [trials,flips]
    | cons x u ih =>
      cases x <;> rw [List.cons_append,trials,trials,flips,flips] <;> omega
  have h := counts (by decide : 1≤2) xs
  rw [word,trials,flips,(f ..).1,(f ..).2]
  omega

end Rule30.ForwardLoom.Books
