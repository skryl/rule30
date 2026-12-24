import Rule30.CouplerStripeSelectBankVoteEastCadenceResult

/-! A bit that changes after each half-period supplies
one further independent digit on every interval of 2ⁿ rounds. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Changes (f : Nat → Nat → Bool) :=
  ∀m i : Nat,f (m+2^i) i=(!f m i)

def AtWord (f : Nat → Nat → Bool) (m n : Nat) (w : Nat → Bool) :=
  ∀i : Nat,i<n → f m i=w i

variable {f : Nat → Nat → Bool} {i j m n : Nat}

theorem Changes.fixed (h : Changes f) (m : Nat) (l : i<n) :
    f (m+2^n) i=f m i := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc]
    by_cases z : i=n
    · subst n
      rw [h,h,Bool.not_not]
    rw [ih _ (by omega),ih _ (by omega)]

theorem Changes.many (h : Changes f) (m d : Nat) (l : i<n) :
    f (m+2^n*d) i=f m i := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ,←Nat.add_assoc,h.fixed _ l,ih]

theorem Changes.odd (h : Changes f) (m i d : Nat) :
    f (m+2^i*(2*d+1)) i=(!f m i) := by
  rw [Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,←Nat.add_assoc,h,
    h.many m d (Nat.lt_succ_self i)]

theorem Changes.supply (h : Changes f) (m n : Nat) (w : Nat → Bool) :
    ∃d : Nat,d<2^n ∧ AtWord f (m+d) n w := by
  induction n with
  | zero => exact ⟨0,by decide,fun _ l => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨d,b,z⟩ := ih
    rw [Nat.pow_succ]
    by_cases e : f (m+d) n=w n
    · refine ⟨d,by omega,?_⟩
      intro i l
      by_cases a : i=n
      · rwa [a]
      exact z i (by omega)
    refine ⟨d+2^n,by omega,?_⟩
    intro i l
    rw [←Nat.add_assoc]
    by_cases a : i=n
    · rw [a,h]
      exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e
    rw [h.fixed _ (by omega)]
    exact z i (by omega)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
