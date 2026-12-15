import Rule30.TwoQuotientStep
import Rule30.Cascade

/-!
Mixed transfers 2→3 and 3→2 conserve the sum of the exponents of
two and three. All unsuccessful divisibility tests preserve the
entire amount. The program may dispatch freely on either outcome.
-/
namespace Rule30.Two.Mix
open Quotient

def Mixed {Q : Type} (p : Program Q) :=
  ∀ q u, p q=some u → (u.d=1 ∧ u.a=2) ∨ (u.d=2 ∧ u.a=1)

def value (c i j : Nat) := 2^i*(3^j*c)
def Core (c : Nat) := c=0 ∨ (c%2≠0 ∧ c%3≠0)

variable {c i j n : Nat} {Q : Type} {p : Program Q}

theorem left (c i j : Nat) : value c (i+1) j=2*value c i j := by
  rw [value,value,Nat.pow_succ];ac_rfl

theorem right (c i j : Nat) : value c i (j+1)=3*value c i j := by
  rw [value,value,Nat.pow_succ];ac_rfl

theorem split_positive (n : Nat) (h : 0<n) :
    ∃ c i j, 0<c ∧ Core c ∧ n=value c i j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n%2=0
    · obtain ⟨c,i,j,g,f,u⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨c,i+1,j,g,f,by rw [left,← u];omega⟩
    by_cases b : n%3=0
    · obtain ⟨c,i,j,g,f,u⟩ := ih (n/3) (by omega) (by omega)
      exact ⟨c,i,j+1,g,f,by rw [right,← u];omega⟩
    exact ⟨n,0,0,h,Or.inr ⟨a,b⟩,by simp [value]⟩

theorem split (n : Nat) :
    ∃ c i j, Core c ∧ n=value c i j ∧ i+j≤n.log2 := by
  by_cases h : n=0
  · exact ⟨0,0,0,Or.inl rfl,by simp [value,h],Nat.zero_le _⟩
  obtain ⟨c,i,j,g,f,u⟩ := split_positive n (by omega)
  refine ⟨c,i,j,f,u,(Nat.le_log2 h).mpr ?_⟩
  rw [u,Nat.pow_add,value]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) j)
    (Nat.le_mul_of_pos_right _ g))

theorem left_limit (h : c%2≠0) (j : Nat) : value c 0 j%2≠0 := by
  induction j with
  | zero => simpa [value] using h
  | succ j ih => rw [right];omega

theorem right_limit (h : c%3≠0) (i : Nat) : value c i 0%3≠0 := by
  induction i with
  | zero => simpa [value] using h
  | succ i ih => rw [left];omega

theorem forward (p : Program Q) (q : Q) (u : Order Q) (h : p q=some u)
    (a : u.d=1) (b : u.a=2) (c i j : Nat) :
    next p (q,value c (i+1) j)=(u.yes,value c i (j+1)) := by
  simp only [next,h,Order.eval,Order.accept,a,b,left,right]
  simp [Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem backward (p : Program Q) (q : Q) (u : Order Q) (h : p q=some u)
    (a : u.d=2) (b : u.a=1) (c i j : Nat) :
    next p (q,value c i (j+1))=(u.yes,value c (i+1) j) := by
  simp only [next,h,Order.eval,Order.accept,a,b,left,right]
  simp [Nat.mul_div_cancel_left _ (by decide : 0<3)]

theorem Mixed.preserve (a : Mixed p) (b : Core c) (q : Q) (i j : Nat) :
    ∃ r s, r+s=i+j ∧ (next p (q,value c i j)).2=value c r s := by
  cases h : p q with
  | none => exact ⟨i,j,rfl,by simp [next,h]⟩
  | some u =>
    rcases b with rfl|⟨f,g⟩
    · exact ⟨i,j,rfl,by simp [next,h,value,Order.eval,Order.accept]⟩
    rcases a _ _ h with ⟨l,r⟩|⟨l,r⟩
    · cases i with
      | zero => exact ⟨0,j,rfl,by simp [next,h,Order.eval,Order.accept,l,left_limit f]⟩
      | succ i => exact ⟨i,j+1,by omega,by rw [forward p q u h l r]⟩
    cases j with
    | zero => exact ⟨i,0,rfl,by simp [next,h,Order.eval,Order.accept,l,right_limit g]⟩
    | succ j => exact ⟨i+1,j,by omega,by rw [backward p q u h l r]⟩

abbrev state (p : Program Q) (q : Q) (n t : Nat) := iterateSource (next p) (q,n) t

theorem state_next (p : Program Q) (q : Q) (n t : Nat) :
    state p q n (t+1)=next p (state p q n t) := by rw [state,compose];rfl

theorem Mixed.invariant (a : Mixed p) (b : Core c) (e : n=value c i j) (q : Q) (t : Nat) :
    ∃ r s, r+s=i+j ∧ (state p q n t).2=value c r s := by
  induction t with
  | zero => exact ⟨i,j,rfl,e⟩
  | succ t ih =>
    obtain ⟨r,s,u,v⟩ := ih
    rw [state_next,← u,← Prod.eta (state p q n t),v]
    exact a.preserve b _ _ _

end Rule30.Two.Mix
