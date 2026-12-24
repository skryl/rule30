import Rule30.CouplerStripeSelectBankCascadeWitness

/-! One set of four ordinary stretches runs all operand
pairs with a common XOR correction. Translating twice leaves the
sender unchanged while reversing the receiver. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {s t n : Nat} {f : Nat → Bool}

def sign (x : Row) (s t n : Nat) (f : Nat → Bool) :=
  command x s t n ^^ delta f t

def Hit (x : Row) (s u n : Nat) (f : Nat → Bool) (z q r : Bool) :=
  command x s u n=q ∧ f u=r ∧ f (u+4)=((q ^^ z) ^^ r)

theorem choose (h : Loaded x s) (l : settledAt x s n≤t)
    (e : delta f t≠delta f (t+interval n)) (q : Bool) :
    ∃u,(u=t ∨ u=t+interval n) ∧ command x s u n=q ∧
      delta f u=(q ^^ sign x s t n f) := by
  by_cases b : command x s t n=q
  · exact ⟨t,Or.inl rfl,b,by rw [sign,b,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]⟩
  refine ⟨t+interval n,Or.inr rfl,?_,?_⟩
  · exact (opposite h l).trans ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ b)
  exact (show ∀a q c d : Bool,a≠q → c≠d → d=(q ^^ (a ^^ c)) by decide) _ _ _ _ b e

theorem trials (h : Loaded x s) (d : Flips x s (n+1) f) (l : settledAt x s (n+1)≤t)
    (e : delta f t≠delta f (t+interval n)) (q r : Bool) :
    ∃k,k<4 ∧ Hit x s (t+interval n*k) n f (sign x s t n f) q r := by
  obtain ⟨u,b,c,m⟩ := choose h (enough h l (Nat.le_succ n)) e q
  have a : settledAt x s (n+1)≤u := by omega
  have y : ∃v,(v=u ∨ v=u+interval (n+1)) ∧ command x s v n=q ∧
      f v=r ∧ delta f v=(q ^^ sign x s t n f) := by
    by_cases w : f u=r
    · exact ⟨u,Or.inl rfl,c,w,m⟩
    refine ⟨u+interval (n+1),Or.inr rfl,(receiver h a).1.trans c,?_,?_⟩
    · exact (d _ a).trans ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ w)
    have z := cycle d a 1
    rwa [Nat.mul_one,m] at z
  obtain ⟨v,k,j,g,i⟩ := y
  have z : Hit x s v n f (sign x s t n f) q r :=
    ⟨j,g,(show ∀a b c d : Bool,a=b → (a ^^ c)=d → c=(d ^^ b) by decide) _ _ _ _ g i⟩
  rw [double] at k
  rcases b with b|b <;> rcases k with k|k
  · exact ⟨0,by decide,by rwa [show t+interval n*0=v by omega]⟩
  · exact ⟨2,by decide,by rwa [show t+interval n*2=v by omega]⟩
  · exact ⟨1,by decide,by rwa [show t+interval n*1=v by omega]⟩
  exact ⟨3,by decide,by rwa [show t+interval n*3=v by omega]⟩

end Rule30.WriteChain.Select.Bank.Cascade
