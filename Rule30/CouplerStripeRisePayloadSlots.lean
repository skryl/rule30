import Rule30.CouplerStripeRisePayloadBreak

/-! Arbitrarily far down the sequence the data slot itself is
skipped as a marker. Otherwise all later markers must lie on the
same side of their pairs and advance exactly two cells forever. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Available (m : Nat) :=
  ∃k a,Rise.At m k a ∧ Hole m (slot k)

variable {m k : Nat} {i j : Int} {a : Bool}

theorem miss (h : ¬Available m) (p : Rise.At m k a) (q : Rank (m+1) j) : slot k≤j := by
  by_cases e : j<slot k
  · have u := Depth.nearSpot k a
    exact False.elim (h ⟨k,a,p,⟨_,⟨k,a,p,rfl⟩,by unfold slot;omega⟩,_,q,e⟩)
  omega

theorem oddSide (h : ¬Available m) (g : ¬Available (m+1)) (p : Rise.At (m+1) k a) :
    a=true := by
  cases a with
  | true => rfl
  | false =>
    obtain ⟨l,b,u⟩ := Rise.existsAt m
    have y : Rank m (spot l b) := ⟨l,b,u,rfl⟩
    have z : Rank (m+1) (spot k false) := ⟨k,false,p,rfl⟩
    have e := y.next z
    have q := miss h u z
    have v : spot k false=spot l b-1 := by
      cases b <;> simp [spot,slot] at e q ⊢ <;> omega
    obtain ⟨j,d⟩ := rank (m+2)
    have w := miss g p d
    rw [v] at z
    have := gap y z d
    have f : slot k=spot k false-1 := by simp [slot,spot]
    omega

theorem regular (h : ¬Available m) (f : ¬Available (m+1)) (g : ¬Available (m+2))
    (p : Rank (m+1) i) (q : Rank (m+2) j) : j=i-2 := by
  have e := p.next q
  obtain ⟨k,a,v,rfl⟩ := p
  have d := miss f v q
  obtain ⟨l,b,w,rfl⟩ := q
  have u := oddSide h f v
  have z := oddSide f g w
  subst a;subst b
  simp [spot,slot] at e d ⊢
  omega

theorem frequent (m : Nat) :
    ∃n,m≤n ∧ n≤m+2+Rise.pulse (m+1) ∧ Available n := by
  obtain ⟨n,i,j,l,r,p,q,u⟩ := changeOfPace (m+1)
  apply Classical.byContradiction
  intro h
  have e : ∀t,m≤t → t≤m+2+Rise.pulse (m+1) → ¬Available t :=
    fun t a b z => h ⟨t,a,b,z⟩
  have y := regular (i:=i) (j:=j) (e (n-1) (by omega) (by omega)) (e _ (by omega) (by omega))
    (e _ (by omega) (by omega))
  rw [show n-1+1=n by omega,show n-1+2=n+1 by omega] at y
  exact u (y p q)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
