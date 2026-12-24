import Rule30.CouplerStripeSelectBankResponsePeriod

/-! At one common index every half-period the same net
operation recurs. All earlier rays return, the old receiver bit
flips, and the next local emission contains the updated bit. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)

attribute [local irreducible] Carrier.ray

structure Trial (x : Row) (j p u d : Nat) (a : Bool) : Prop where
  pulse : Relay.Emits x j u (u+d) (ray x u j ^^ a)
  flip : ray x (u+p) j=(!ray x u j)
  west : Agree (↑j-1) (ray x (u+p)) (ray x u)

def Reuse (x : Row) (j p t : Nat) (a : Bool) :=
  ∃d,0<d ∧ d≤p ∧ ∀k,Trial x j p (t+p*k) d a

variable {x : Row} {s j t p : Nat} {a : Bool}

theorem short (h : Live x s j p) (l : s+p≤t) : next x j p t≤t+p := by
  obtain ⟨a,_⟩ := returns h (by omega : s≤t)
  apply Nat.le_of_not_lt
  intro e
  have b := Cascade.emits (returns h (by omega : s≤t+p)).1
  have c := b.2.2 _ e (Cascade.stamp a.2.1)
  rw [periodic h l] at c
  have g := h.positive
  omega

theorem routine (h : Live x s j p) (l : s+p≤t) (e : changed x j p t=a) :
    Reuse x j p t a := by
  have m := (returns h (by omega : s≤t)).1
  have b := short h l
  have y := m.1
  refine ⟨next x j p t-t,by omega,by omega,fun k => ?_⟩
  have z : s≤t+p*k := by omega
  refine ⟨?_,h.active.flips _ z,h.west _ z⟩
  obtain ⟨c,d⟩ := again h l k
  have f : out x j p (t+p*k)=(ray x (t+p*k) j ^^ a) := by
    rw [←e,←d,changed,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have q := (returns h z).1
  rw [c,f,show next x j p t+p*k=t+p*k+(next x j p t-t) by omega] at q
  exact q

theorem both (r : Reuse x j p t a) (k : Nat) (b : Bool) :
    ∃i d,(i=k ∨ i=k+1) ∧ 0<d ∧ d≤p ∧ ray x (t+p*i) j=b ∧
      Relay.Emits x j (t+p*i) (t+p*i+d) (b ^^ a) := by
  obtain ⟨d,u,v,g⟩ := r
  obtain ⟨i,c,e⟩ : ∃i,(i=k ∨ i=k+1) ∧ ray x (t+p*i) j=b := by
    by_cases f : ray x (t+p*k) j=b
    · exact ⟨k,Or.inl rfl,f⟩
    refine ⟨k+1,Or.inr rfl,?_⟩
    rw [Nat.mul_succ,←Nat.add_assoc,(g k).flip]
    exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ f
  exact ⟨i,d,c,u,v,e,by rw [←e];exact (g i).pulse⟩

end Rule30.WriteChain.Select.Bank.Response
