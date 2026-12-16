import Rule30.QuickLibrarySteerPicketVaultStrip

namespace Rule30.Quick.Seven.Library.Steer.Picket.Vault
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Either permanent silence follows from a finite eastern prefix,
or every fixed strip eventually agrees exactly with the stock at
all visits. This is a pointwise statement, with no uniform date. -/

def poised (x : Row) := ∀j : Int, ∃y : Row, (∀i<j,x i=y i) ∧ ∃n,trip y n
def silent (x : Row) := ∀n,run x (4*n) 2=true

variable {x y : Row} {n : Nat}

theorem agree {j : Int} (a : ∀i<j,x i=y i) (t : Nat) (i : Int) (l : i+t<j) :
    run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact a _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem snoc (x : Row) (k n : Nat) :
    count x k (n+1)=count x k n+miss (run x (4*n)) k := by
  induction n generalizing x with
  | zero => simp [count,run]
  | succ n ih =>
    rw [count,ih,←run_add,show 4+4*n=4*(n+1) by omega]
    simp only [count,Nat.add_assoc]

theorem increases (x : Row) (k : Nat) {m n : Nat} (l : m≤n) :
    count x k m≤count x k n := by
  induction n with
  | zero => rw [show m=0 by omega];exact Nat.le_refl _
  | succ n ih =>
    by_cases u : m=n+1
    · rw [u];exact Nat.le_refl _
    rw [snoc]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem still (h : Head x) (s : silent x) (p : poised x) (k m : Nat) :
    count x k m < 134^k := by
  obtain ⟨y,e,n,a⟩ := p (span k+4*m)
  have d : 3≤span k := by unfold span;omega
  have g : Head y := by
    intro i l
    rw [←e _ (by omega),h _ l]
  have l : m≤n := by
    by_cases u : m≤n
    · exact u
    have z := agree e (4*n) 2 (by omega)
    rw [s n,a.2] at z
    contradiction
  have eq (u : Nat) (w : u≤m) : count x k u=count y k u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      have b : Prefix (run x (4*u)) (span k) ↔ Prefix (run y (4*u)) (span k) := by
        constructor
        · intro q i r
          rw [←agree e _ _ (by omega),q _ r]
        intro q i r
        rw [agree e _ _ (by omega),q _ r]
      rw [snoc,snoc,ih (by omega)]
      unfold miss
      split <;> rename_i r
      · rw [if_pos (b.mp r)]
      rw [if_neg (mt b.mpr r)]
  rw [eq m (by omega)]
  exact Nat.lt_of_le_of_lt (increases _ _ l) (bound _ g a)

theorem settles (h : Head x) (s : silent x) (p : poised x) (k : Nat) :
    ∃N,∀n≥N,Prefix (run x (4*n)) (span k) := by
  apply Classical.byContradiction
  intro e
  have many (b : Nat) : ∃m, b≤count x k m := by
    induction b with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨m,l⟩ := ih
      have u : ∃n≥m,¬Prefix (run x (4*n)) (span k) := by
        apply Classical.byContradiction
        intro g
        apply e
        exact ⟨m,fun n r => Classical.byContradiction fun w => g ⟨n,r,w⟩⟩
      obtain ⟨n,r,w⟩ := u
      refine ⟨n+1,?_⟩
      rw [snoc,miss,if_neg w]
      exact Nat.succ_le_succ (Nat.le_trans l (increases x k r))
  obtain ⟨m,l⟩ := many (134^k)
  exact Nat.not_lt_of_ge l (still h s p k m)

end Rule30.Quick.Seven.Library.Steer.Picket.Vault
