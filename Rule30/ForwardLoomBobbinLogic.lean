import Rule30.ForwardLoomBobbinHead

namespace Rule30.ForwardLoom.Bobbin.Logic

open HiddenTile.Ivy.Fifo (Word line config)

/-- A single extra zero after two independently selected records
makes emptiness compute NAND in Bobbin's original five rules. -/
def bit (b : Bool) := if b then Y else X

def pair (a b : Bool) := bit a ++ bit b ++ [false]

theorem loop (n : Nat) : line source (pair true true) (5*n)=pair true true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [five,ih];rfl

theorem forever (k : Nat) : line source (bit true ++ bit true ++ [false]) k ≠ [] := by
  intro h
  have v := blank _ k (4*k) h
  rw [show k+4*k=5*k by omega] at v
  have z := loop k
  exact List.cons_ne_nil _ _ (z.symm.trans v)

theorem first (w : Word) {n : Nat} (a : line source w n≠[])
    (b : line source w (n+1)=[]) (k : Nat) :
    line source w k=[] ↔ n+1≤k := by
  constructor
  · intro h
    by_cases l : n+1≤k
    · exact l
    have z := blank _ k (n-k) h
    rw [Nat.add_sub_of_le (by omega)] at z
    contradiction
  intro h
  have z := blank _ (n+1) (k-(n+1)) b
  rwa [Nat.add_sub_of_le h] at z

theorem exact (a b : Bool) (k : Nat) :
    line source (pair a b) k=[] ↔
      ¬(a=true ∧ b=true) ∧ 23+10*a.toNat+5*b.toNat≤k := by
  cases a <;> cases b
  · simpa using first (pair false false) (n:=22) (by decide +kernel) rfl k
  · simpa using first (pair false true) (n:=27) (by decide +kernel) rfl k
  · simpa using first (pair true false) (n:=32) (by decide +kernel) rfl k
  · exact iff_of_false (forever _) (by simp)

theorem blocks (a b : Bool) (k : Nat) :
    line source (bit a ++ bit b ++ [false]) (5*k) = [] ↔
    (¬(a=true ∧ b=true)) ∧ 5+2*a.toNat+b.toNat ≤ k := by
  rw [←pair,exact]
  apply and_congr_right
  intro _
  omega

end Rule30.ForwardLoom.Bobbin.Logic
