import Rule30.ForwardLoomBooksScript

/-! The moving delays implement a positional sum of the
reflected ranks, with the bit representing its orientation. -/
namespace Rule30.ForwardLoom.Books
open SparseTag (Line Token)
open SparseTag.Books (shift account charge)
open Weave (Script score value trials points update)
open Scale (flips)
open Balance (signed)

theorem ledger {m a : Nat} (l : a≤m) (xs : Line) (s : Bool) (z : Int) :
    (score (main m a xs) s:Int)-2*↑(total m xs.length)+2*signed s z=
      2*signed (value (main m a xs) s) (account m a z xs) := by
  induction xs generalizing m a s z with
  | nil => simp [main,score,total,value,account]
  | cons b xs ih =>
    rw [List.length_cons,total]
    cases b with
    | none =>
      have h := ih (by omega : m≤2*m) s (z-m)
      rw [main,(checking ..).1,(checking ..).2,account]
      cases s <;> simp [signed,points] at * <;> omega
    | some b =>
      cases b with
      | false =>
        have h := ih (by omega : a≤2*m) (!s) (shift a z false)
        rw [main,(checking ..).1,(checking ..).2,account,score,value,update]
        cases s <;> simp [signed,points,update,shift] at * <;> omega
      | true =>
        have h := ih (by omega : a≤2*m) s (shift a z true)
        rw [main,(checking ..).1,(checking ..).2,account]
        cases s <;> simp [signed,points,shift] at * <;> omega

theorem free (xs : Line) (s : Bool) : score (pad xs) s=0 := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | none => simp [pad,score,points,update,ih]
    | some b => cases b <;> simp [pad,score,points,update,ih]

theorem tally (xs : Line) (s : Bool) :
    (score (word xs) s:Int)-↑(limit xs.length)=
      ↑s.toNat+2*signed (value (main 2 1 xs) s) (charge xs) := by
  have h := ledger (by decide : 1≤2) xs s 0
  rw [show signed s 0=0 by cases s <;> rfl] at h
  rw [word,score,update,Balance.add,free,limit,charge,
    show points (some true) s=s.toNat by cases s <;> rfl]
  omega

theorem verdict (xs : Line) (s : Bool) :
    score (word xs) s≠limit xs.length ↔ charge xs≠0 ∨ s=true := by
  have h := tally xs s
  unfold signed at h
  cases s <;> simp at h ⊢ <;> split at h <;> omega

end Rule30.ForwardLoom.Books
