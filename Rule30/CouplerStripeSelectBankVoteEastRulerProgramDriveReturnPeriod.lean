import Rule30.CouplerStripeSwitchRegisterRight

/-! Three additional moving registers cost only a factor of
four in an even return period. This holds for every Rule 30 row
with a periodic right-moving suffix, with no tile hypotheses. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] right

private theorem evenCancel {g : Nat → Bool} {b : Bool}
    (h : ∀t,g (t+1)=(g t ^^ b)) (k : Nat) : g (k*2)=g 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul,show k*2+2=k*2+1+1 by omega,h,h,ih]
    exact (show ∀a c : Bool,((a ^^ c) ^^ c)=a by decide) _ _

private theorem variance {u c : Nat → Bool} {a b : Bool} {p : Nat}
    (h : ∀t,u (t+1)=(u t ^^ (b && !c t))) (j : ∀t,(c (p+t) ^^ c t)=a)
    (e : 2 ∣ p) : u (p*2)=u 0 := by
  let v := fun t => u (p+t) ^^ u t
  have l (t : Nat) : v (t+1)=(v t ^^ (a && b)) := by
    unfold v
    rw [←Nat.add_assoc,h,h,←j t]
    exact (show ∀r s d f q : Bool,((r ^^ (q && !d)) ^^ (s ^^ (q && !f)))=
      ((r ^^ s) ^^ ((d ^^ f) && q)) by decide) _ _ _ _ _
  have q : v p=v 0 := by
    obtain ⟨k,j⟩ := e
    rw [j,Nat.mul_comm]
    exact evenCancel l k
  unfold v at q
  rw [Nat.add_zero] at q
  rw [Nat.mul_two]
  exact (show ∀r s t : Bool,(r ^^ s)=(s ^^ t) → r=t by decide) _ _ _ q

variable {x : Row} {i : Int} {p : Nat}

theorem Cycle.triple (h : Cycle x (i+3) p) (e : 2 ∣ p) : Cycle x i (p*4) := by
  have h₁ : Cycle x (i+2) (p*2) :=
    Cycle.double (i:=i+2) (by rwa [show i+2+1=i+3 by omega])
  have h₂ : Cycle x (i+1) (p*2*2) :=
    Cycle.double (i:=i+1) (by rwa [show i+1+1=i+2 by omega])
  intro j l
  by_cases k : i+1≤j
  · rw [show p*4=p*2*2 by omega]
    exact h₂ j k
  rw [show j=i by omega]
  let c := fun t => right x t (i+2)
  let u := fun t => right x (p*2+t) i ^^ right x t i
  let a := c p ^^ x (i+2)
  let b := right x (p*2) (i+1) ^^ x (i+1)
  have ga (t : Nat) : (c (p+t) ^^ c t)=a := by
    unfold c
    rw [add]
    exact flip (i:=i+2) (x:=right x p) (y:=x)
      (by rwa [show i+2+1=i+3 by omega]) t
  have gb (t : Nat) : (right x (p*2+t) (i+1) ^^ right x t (i+1))=b := by
    rw [add]
    exact flip (i:=i+1) (x:=right x (p*2)) (y:=x)
      (by rwa [show i+1+1=i+2 by omega]) t
  have gu (t : Nat) : u (t+1)=(u t ^^ (b && !c t)) := by
    unfold u c
    rw [←Nat.add_assoc,advance,advance,h₁.later t (i+2) (by omega),←gb t]
    exact (show ∀r s d f q : Bool,((r ^^ (d || q)) ^^ (s ^^ (f || q)))=
      ((r ^^ s) ^^ ((d ^^ f) && !q)) by decide) _ _ _ _ _
  have eq := variance gu ga e
  unfold u at eq
  rw [Nat.add_zero,start,show p*2+p*2=p*4 by omega] at eq
  exact (show ∀r s t : Bool,(r ^^ s)=(s ^^ t) → r=t by decide) _ _ _ eq

theorem Cycle.blocks (h : Cycle x i p) (e : 2 ∣ p) (n : Nat) :
    Cycle x (i-3*↑n) (p*4^n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    apply Cycle.triple _ (Nat.dvd_mul_right_of_dvd e _)
    rwa [show i-3*↑(n+1:Nat)+3=i-3*↑n by omega]

end Rule30.WriteChain.Switch.Register
