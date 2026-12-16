import Rule30.CopperGuardSuffix

/-!
A finite certificate for an upper bound on the last possible deadline.
A valid ticket carries its own effective timestamp. Crossing a cut means
the corresponding run has already started and its deadline is still ahead.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
variable {α β : Type}

structure Calendar (α β : Type) where
  start : α → Nat
  date : α × β → Nat
  valid : α × β → Bool

namespace Calendar

variable (c : Calendar α β) (u : Nat) (xs : List (α × β))

def crosses (z : α × β) := c.valid z && decide (c.start z.1≤u) && decide (u≤c.date z)

def Packed :=
  (∀ z∈xs, c.crosses u z=true) ∧
  ∀ i j (a : i<xs.length) (b : j<xs.length), c.date xs[i]=c.date xs[j] → i=j

def limit := u+(xs.map c.date).sum

theorem limit_ge : u≤c.limit u xs := Nat.le_add_right _ _

theorem dominates (z : α × β) (h : z∈xs) : c.date z≤c.limit u xs := by
  have e : c.date z≤(xs.map c.date).sum := by
    induction xs with
    | nil => simp at h
    | cons y ys ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with p|p
      · rw [p]; omega
      have := ih p
      omega
  unfold limit
  omega

theorem augment (a : c.Packed u xs) (z : α × β) (h : c.crosses u z=true)
    (e : c.limit u xs<c.date z) : c.Packed u (z::xs) := by
  constructor
  · intro y b
    rcases List.mem_cons.mp b with v|v
    · rwa [v]
    exact a.1 y v
  intro i j l r v
  cases i <;> cases j
  · rfl
  · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at v
    exact (Nat.not_le.mpr e (v.symm ▸ c.dominates u xs _ (List.getElem_mem _))).elim
  · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at v
    exact (Nat.not_le.mpr e (v ▸ c.dominates u xs _ (List.getElem_mem _))).elim
  · simp only [List.getElem_cons_succ] at v
    exact congrArg Nat.succ (a.2 _ _ _ _ v)

def Width (k a : Nat) := ∀ t≥a, ∀ vs, c.Packed t vs → vs.length≤k

def Dense (k : Nat) := ∀ n, ∃ t≥n, ∃ vs, c.Packed t vs ∧ vs.length=k

theorem limsup {k a : Nat} (h : c.Width k a) :
    ∃ r≤k, ∃ b, c.Width r b ∧ c.Dense r := by
  induction k generalizing a with
  | zero =>
    refine ⟨0,by omega,a,h,?_⟩
    intro n
    exact ⟨n,by omega,[],by simp [Packed],rfl⟩
  | succ k ih =>
    by_cases d : c.Dense (k+1)
    · exact ⟨k+1,by omega,a,h,d⟩
    have e : ∃n, ∀ t≥n, ∀ vs, c.Packed t vs → vs.length≠k+1 := by
      apply Classical.byContradiction
      intro b
      apply d
      intro n
      apply Classical.byContradiction
      intro v
      exact b ⟨n,fun t l ys p w => v ⟨t,l,ys,p,w⟩⟩
    obtain ⟨n,l⟩ := e
    have g : c.Width k (a+n) := by
      intro t r ys p
      have := h t (by omega) ys p
      have := l t (by omega) ys p
      omega
    obtain ⟨r,v,b,y,z⟩ := ih g
    exact ⟨r,by omega,b,y,z⟩

end Calendar

end Rule30.Copper.GuardSuffix
