import Rule30.CouplerStripeRiseLimitMask

/-! Two consecutive single-cell advances are impossible.
Thus at every rank one of the next two cells is missing from
the seed's entire marker sequence. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {i j r : Int} {m : Nat}

theorem opposite (p : Rank m i) : Opp (Depth.base true) i (Rise.pulse m) := by
  have d := p.depth
  obtain ⟨k,a,h,rfl⟩ := p
  have c := Depth.prefixCycle h.2
  intro t
  have y := Switch.Register.flip c t
  have e : right (Depth.base true) (Depth.period (m+4)) (spot k a)=true := h.2.mark
  rw [e,Depth.origin _ _ (by omega)] at y
  rw [Rise.pulse,Switch.Register.add]
  exact (show ∀a b : Bool,(a ^^ b)=(true ^^ false) → a=(!b) by decide) _ _ y

theorem gap (p : Rank m i) (q : Rank (m+1) (i-1)) (h : Rank (m+2) j) :
    j<i-2 := by
  have l := q.next h
  by_cases e : j=i-2
  · rw [e] at h
    have z := opposite h 0
    have b := opposite q
    rw [Rise.twice,←Nat.two_mul] at b
    have u : ∃n,Rise.pulse m=2*n := by
      rw [Rise.pulse,Pivot.period]
      exact ⟨65536*2^m,by omega⟩
    have f := third (opposite p) b u
    have a : Rise.pulse (m+2)=2*(2*Rise.pulse m) := by rw [Rise.twice,Rise.twice];omega
    rw [Nat.add_zero,a,Switch.Register.start,f] at z
    exact False.elim ((show ∀v : Bool,v≠(!v) by decide) _ z)
  omega

structure Hole (m : Nat) (r : Int) : Prop where
  before : ∃i,Rank m i ∧ r<i
  later : ∃j,Rank (m+1) j ∧ j<r

theorem nearby (p : Rank m i) : Hole m (i-1) ∨ Hole (m+1) (i-2) := by
  obtain ⟨j,q⟩ := rank (m+1)
  have := p.next q
  by_cases w : j<i-1
  · exact Or.inl ⟨⟨i,p,by omega⟩,j,q,w⟩
  rw [show j=i-1 by omega] at q
  obtain ⟨k,h⟩ := rank (m+2)
  exact Or.inr ⟨⟨i-1,q,by omega⟩,k,h,gap p q h⟩

theorem Hole.separates (h : Hole m r) {n : Nat} (p : Rank n i) :
    (r<i ↔ n≤m) ∧ (i<r ↔ m<n) := by
  obtain ⟨j,q,u⟩ := h.before
  obtain ⟨k,g,w⟩ := h.later
  by_cases e : n≤m
  · have := p.farther q e;omega
  have := g.farther p (by omega)
  omega

theorem Hole.missing (h : Hole m r) : ¬∃n,Rank n r := by
  rintro ⟨n,v⟩
  have := h.separates v
  omega

theorem Hole.bound (h : Hole m r) : r+↑m< -15 := by
  obtain ⟨i,p,b⟩ := h.before
  have := p.depth
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
