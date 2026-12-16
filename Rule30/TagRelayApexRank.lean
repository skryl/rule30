import Rule30.HiddenTileHollySixteenTack

/-! Rank counted by first occurrences. Each permutation preserves
it, and a map with a single collision pair loses at most one. -/

namespace Rule30.TagRelay.Apex.Rank
open HiddenTile.Holly.Home.Sixteen (Nibble)

abbrev Table := Nibble → Nibble

def label (n : Nat) : Nibble := ⟨n%16,Nat.mod_lt _ (by decide)⟩

def duplicate (f : Table) (n : Nat) :=
  (List.finRange 16).any (fun j => decide (j.val<n) && f j==f (label n))

theorem seen (f : Table) (n : Nat) : duplicate f n=true ↔
    ∃ j : Nibble, j.val<n ∧ f j=f (label n) := by
  have u : ∀ i : Nibble, i ∈ List.finRange 16 := by decide +kernel
  simp [duplicate,List.any_eq_true,u]

/-- The number of distinct outputs in the first n entries, counted
at their first occurrence. -/
def rank (f : Table) : Nat → Nat
  | 0 => 0
  | n+1 => rank f n + if duplicate f n then 0 else 1

def Single (g : Table) (b : Bool) :=
  ∃ a b' : Nibble, ∀ i j, i≠j → g i=g j → b=true ∧ ((i=a ∧ j=b') ∨ (i=b' ∧ j=a))

private theorem previous (f g : Table) (n : Nat)
    (e : duplicate f n=true) : duplicate (g ∘ f) n=true := by
  obtain ⟨i,l,h⟩ := (seen _ _).mp e
  exact (seen _ _).mpr ⟨i,l,congrArg g h⟩

theorem preserved (f g : Table) (n : Nat) (l : n≤16)
    (h : ∀ i j : Nibble, i.val<n → j.val<n → g (f i)=g (f j) → f i=f j) :
    rank f n=rank (g ∘ f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d : duplicate f n=duplicate (g ∘ f) n := by
      apply Bool.eq_iff_iff.mpr
      refine ⟨previous _ _ _,fun e => ?_⟩
      obtain ⟨i,a,b⟩ := (seen _ _).mp e
      have w : (label n).val=n := Nat.mod_eq_of_lt (by omega)
      exact (seen _ _).mpr ⟨i,a,h i _ (by omega) (by omega) b⟩
    rw [rank,rank,d,ih (by omega) (fun i j a b => h i j (by omega) (by omega))]

private theorem first_loss (f g : Table) (b : Bool) (h : Single g b)
    (n : Nat) (l : n≤16) (p : duplicate f n=false) (q : duplicate (g ∘ f) n=true) :
    b=true ∧ rank f n=rank (g ∘ f) n := by
  obtain ⟨k,t,e⟩ := (seen _ _).mp q
  have fresh : ∀ j : Nibble, j.val<n → f (label n)≠f j :=
    fun j a z => Bool.false_ne_true (p.symm.trans ((seen _ _).mpr ⟨j,a,z.symm⟩))
  obtain ⟨u,v,w⟩ := h
  obtain ⟨a,r⟩ := w _ _ (fresh k t) e.symm
  refine ⟨a,preserved f g n l ?_⟩
  intro i j c d z
  by_cases y : f i=f j
  · exact y
  have s := (w _ _ y z).2
  have x : f (label n)=f i ∨ f (label n)=f j := by
    rcases r with r|r <;> rcases s with s|s <;> simp [r,s]
  exact False.elim (x.elim (fresh i c) (fresh j d))

theorem step (f g : Table) (b : Bool) (h : Single g b) (n : Nat) (l : n≤16) :
    rank f n ≤ rank (g ∘ f) n+b.toNat := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    have w := ih (by omega)
    rw [rank,rank]
    cases p : duplicate f n with
    | true => rw [previous f g n p];simp;omega
    | false =>
      cases q : duplicate (g ∘ f) n with
      | false => simp;omega
      | true =>
        obtain ⟨e,r⟩ := first_loss _ _ _ h n (by omega) p q
        rw [e,r]
        simp

theorem identity : rank id 16=16 := by decide +kernel

theorem script {α : Type} (apply : α → Table) (charge : α → Bool)
    (h : ∀ c, Single (apply c) (charge c)) (cs : List α) (f : Table) :
    rank f 16 ≤ rank (fun i => cs.foldl (fun j c => apply c j) (f i)) 16 +
      (cs.map (fun c => (charge c).toNat)).sum := by
  induction cs generalizing f with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have a := step f _ _ (h c) 16 (by decide)
    have t := ih (apply c ∘ f)
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,Function.comp_apply] at t ⊢
    omega

end Rule30.TagRelay.Apex.Rank
