import Rule30.TraceShiftTransfer

/-!
Each consecutive group of 2^n fully initialized receivers on the
same orbit sees every n-bit word exactly once. The same holds of
their outputs, considered separately.
-/
namespace Rule30.TraceShift.Edge

def Fits (f : Nat → Nat → Bool) (w : Nat → Bool) (n k : Nat) :=
  ∀ i<n, f k i=w i

def Splits (f : Nat → Nat → Bool) (K n : Nat) :=
  ∀ i<n, ∀ k≥K, f (k+2^i) i= !(f k i) ∧ ∀ j<i, f (k+2^i) j=f k j

def Once (f : Nat → Nat → Bool) (K n : Nat) (w : Nat → Bool) :=
  ∃ a, a<2^n ∧ Fits f w n (K+a) ∧ ∀ b, b<2^n → Fits f w n (K+b) → b=a

theorem unique {f : Nat → Nat → Bool} {K n : Nat} (g : Splits f K n)
    (w : Nat → Bool) : Once f K n w := by
  induction n with
  | zero =>
    refine ⟨0,by decide,fun i hi => (Nat.not_lt_zero _ hi).elim,?_⟩
    intro b l _;simp only [Nat.pow_zero] at l;omega
  | succ n ih =>
    obtain ⟨a,l,h,r⟩ := ih fun i hi => g i (by omega)
    obtain ⟨e,t⟩ := g n (by omega) (K+a) (by omega)
    rw [Nat.add_assoc] at e
    simp only [Nat.add_assoc] at t
    have old (b : Nat) (j : b<2^(n+1)) (v : Fits f w (n+1) (K+b)) :
        b=a ∨ b=a+2^n := by
      by_cases p : b<2^n
      · exact Or.inl (r b p (fun i hi => v _ (by omega)))
      rw [Nat.pow_succ] at j
      have z : b-2^n=a := by
        apply r _ (by omega)
        intro i hi
        have u := (g n (by omega) (K+(b-2^n)) (by omega)).2 i hi
        rw [show K+(b-2^n)+2^n=K+b by omega] at u
        exact u.symm.trans (v _ (by omega))
      exact Or.inr (by omega)
    by_cases test : f (K+a) n=w n
    · refine ⟨a,by rw [Nat.pow_succ];omega,?_,?_⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|l
        · exact test
        exact h _ l
      intro b j v
      rcases old b j v with u|rfl
      · exact u
      have m := v n (by omega)
      rw [e,test] at m
      simp at m
    have b : f (K+(a+2^n)) n=w n := by
      rw [e]
      cases y : f (K+a) n <;> cases z : w n <;> simp_all
    refine ⟨a+2^n,by rw [Nat.pow_succ];omega,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|l
      · exact b
      exact (t _ l).trans (h _ l)
    intro d j v
    rcases old d j v with rfl|z
    · exact False.elim (test (v _ (by omega)))
    exact z

end Rule30.TraceShift.Edge
