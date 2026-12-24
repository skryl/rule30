import Rule30.CouplerStripeRiseOffsetCompare

/-! Take one odd multiple at each rank, with a fixed offset. A
single discrepancy forces one eventual constant marker even though
the odd multiples themselves need have no common bound. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Deep (x : Row) (a b : Nat) (f : Nat → Nat) :=
  ∀r : Int,∃m s i,0<s ∧ s+b=a+unit m (f m) ∧ Visit x (tick s) i ∧ i<r

variable {x : Row} {a b : Nat} {r : Int} {f : Nat → Nat}

theorem headBound (x : Row) (a b : Nat) (f : Nat → Nat) (n : Nat) :
    ∃l : Int,∀m s : Nat,∀i : Int,m<n → s+b=a+unit m (f m) →
      Visit x (tick s) i → l≤i := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨l,u⟩ := ih
    by_cases p : ∃s i,s+b=a+unit n (f n) ∧ Visit x (tick s) i
    · obtain ⟨s,i,e,h⟩ := p
      refine ⟨min l i,?_⟩
      intro m v j b c d
      by_cases q : m=n
      · subst m
        rw [show v=s by omega] at d
        rw [d.unique h]
        omega
      have := u m v j (by omega) c d
      omega
    refine ⟨l,?_⟩
    intro m v j b c d
    by_cases q : m=n
    · subst m
      exact False.elim (p ⟨v,j,c,d⟩)
    exact u m v j (by omega) c d

theorem Mismatch.bounded (d : Mismatch x a b r) (p : Pivot.Enabled x) (f : Nat → Nat) :
    ¬Deep x a b f := by
  obtain ⟨l,h⟩ := headBound x a b f (-r).toNat
  intro g
  obtain ⟨m,s,i,c,e,v,u⟩ := g (min l r)
  by_cases w : m<(-r).toNat
  · have := h m s i w e v
    omega
  have := v.unique (d.stop p (by omega) e c)
  omega

theorem after (m v : Nat) : m<unit m v := by
  have u : m<2^m := Nat.lt_two_pow_self
  rw [unit,Nat.mul_add,Nat.mul_one]
  omega

theorem deep (p : Pivot.Enabled x) (d : Aligned x a b) (f : Nat → Nat) : Deep x a b f := by
  intro r
  let m := b+(-r).toNat
  obtain ⟨j,k⟩ := rank m
  have z := after m (f m)
  have l : b≤m := by unfold m;omega
  exact ⟨m,a+unit m (f m)-b,j,by omega,by omega,readAt (v:=f m) d p k (by omega) (by omega),
    by have := k.depth;unfold m at *;omega⟩

theorem criterion (p : Pivot.Enabled x) : Deep x a b f ↔ Aligned x a b := by
  constructor
  · intro e
    by_cases d : Aligned x a b
    · exact d
    obtain ⟨_,u⟩ := mismatch p a b d
    exact False.elim (u.bounded p f e)
  exact fun d => deep p d f

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
