import Rule30.QuickLibrarySteerPicketRimFront

namespace Rule30.Quick.Seven.Library.Steer.Picket.Rim
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A silent row whose arbitrarily remote continuations can
still produce a report must be exactly the period-seven stock. -/

variable {x : Row} {i : Int} {n : Nat}

theorem Front.zero (p : Prefix x i) (d : x i ≠ stock i) : Front x 0 i := by
  refine ⟨fun j l => ?_,?_⟩
  · rw [background];exact p j l
  rw [background];exact d

theorem stock_or_front (h : Head x) : x=stock ∨ ∃i,Front x 0 i := by
  by_cases e : ∃i,Front x 0 i
  · exact Or.inr e
  have all (k : Nat) : Prefix x (2+k) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      intro j l
      by_cases q : j=2+k
      · subst j
        exact Classical.byContradiction (fun w => e ⟨_,Front.zero ih w⟩)
      exact ih _ (by omega)
  exact Or.inl (funext fun i => all i.toNat i (by omega))

theorem unique (h : Head x) (s : silent x) (p : poised x) : x=stock := by
  rcases stock_or_front h with e | ⟨i,e⟩
  · exact e
  have u := (fitted 0 i).2
  obtain ⟨N,q⟩ := settles h s p (i.toNat+30)
  exact False.elim (e.missing _ N (by unfold span;omega) (q N (by omega)))

theorem sealed (h : Head x) (s : silent x) (p : x≠stock) :
    ∃j : Int,∀y : Row,(∀i<j,x i=y i) → ∀m,¬trip y m := by
  apply Classical.byContradiction
  intro g
  apply p
  apply unique h s
  intro j
  apply Classical.byContradiction
  intro d
  exact g ⟨j,fun y a m b => d ⟨y,a,m,b⟩⟩

theorem Front.deadline (f : Front x 0 i) (h : Head x) (a : trip x n)
    (k : Nat) (u : i+cap (profile 0 i)<span k) : n<134^k := by
  have eq (m : Nat) : count x k m=m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [snoc,ih,miss,if_neg (f.missing _ _ u)]
  have z := bound k h a
  rw [eq] at z
  exact z

theorem hop (h : Prefix x 9) (p : x 9=false) (a : trip x n) : n<17956 := by
  have f := Front.zero h (by rw [p];decide : x 9≠stock 9)
  have u := pulse 9 (by decide)
  exact f.deadline (fun i l => h _ (by omega)) a 2 (by rw [u];decide)

end Rule30.Quick.Seven.Library.Steer.Picket.Rim
