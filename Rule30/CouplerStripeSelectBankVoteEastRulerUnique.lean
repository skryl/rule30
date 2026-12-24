import Rule30.CouplerStripeSelectBankVoteEastRulerWord

/-! Every n-bit word appears once in every interval
of 2ⁿ consecutive rounds. The proof uses only the toggle law. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {f : Nat → Nat → Bool} {i j m n : Nat}

theorem Changes.distinct (h : Changes f) (m : Nat) (a : i<j) (b : j<i+2^n) :
    ∃k : Nat,k<n ∧ f (m+i) k≠f (m+j) k := by
  obtain ⟨k,u,d⟩ := factor (j-i) (by omega)
  have e : j=i+2^k*(2*u+1) := by omega
  have l : k<n := by
    by_cases z : n≤k
    · have r : 2^n≤2^k := Nat.pow_le_pow_right (by decide) z
      have v := Nat.mul_le_mul_left (2^k) (show 1≤2*u+1 by omega)
      rw [Nat.mul_one] at v
      omega
    omega
  refine ⟨k,l,?_⟩
  rw [e,←Nat.add_assoc,h.odd]
  exact (show ∀b : Bool,b≠(!b) by decide) _

theorem Changes.once (h : Changes f) (m n : Nat) (w : Nat → Bool) :
    ∃d : Nat,d<2^n ∧ AtWord f (m+d) n w ∧
      ∀e : Nat,e<2^n → AtWord f (m+e) n w → e=d := by
  obtain ⟨d,l,c⟩ := h.supply m n w
  refine ⟨d,l,c,?_⟩
  intro e b u
  rcases Nat.lt_trichotomy e d with z|z|z
  · obtain ⟨k,g,v⟩ := h.distinct (n:=n) m z (by omega)
    exact False.elim (v ((u _ g).trans (c _ g).symm))
  · exact z
  obtain ⟨k,g,v⟩ := h.distinct (n:=n) m z (by omega)
  exact False.elim (v ((c _ g).trans (u _ g).symm))

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
