import Rule30.CouplerStripeRiseLimitPeriod

/-! Place a high exactly in a gap in the original marker
sequence. Subsequent addresses can never pass it. This is uniform
over every continuation farther to the west. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def raise (i : Int) : Row := fun j => if j=i then true else Depth.base true j

variable {x : Row} {i : Int} {m s : Nat}

theorem Hole.input (h : Hole m i) : Pivot.Enabled (raise i) ∧ First (raise i) i := by
  have l := h.bound
  have f : Shared (-14) (raise i) (Depth.base true) :=
    fun j e => by rw [raise,if_neg (by omega)]
  have z (j : Int) (u : -14≤j) (w : j<0) := (f j u).trans (Depth.origin _ _ w)
  have a : raise i i=true := by rw [raise,if_pos rfl]
  refine ⟨⟨⟨fun j u => f _ (by omega),z _ (by decide) (by decide),
    z _ (by decide) (by decide)⟩,z _ (by decide) (by decide),i,a,?_⟩,by omega,a,?_⟩
  · intro j u
    rw [raise,if_neg (by omega),Depth.origin true j (by omega)]
  intro j u w
  rw [raise,if_neg (by omega),Depth.origin _ _ w]

theorem initialAt (p : Pivot.Enabled x) (d : First x i) : Mismatch x 0 0 i := by
  have u : x≠Depth.base true := by
    intro e
    have a := d.bit
    rw [e,Depth.origin _ _ d.neg] at a
    contradiction
  obtain ⟨j,z,f⟩ := initial p u
  rwa [d.unique z]

theorem Hole.exact (h : Hole m i) (p : Pivot.Enabled x) (d : First x i) (l : 0<s) :
    Visit x (tick s) i ↔ 2^(m+1) ∣ s := by
  simpa using schedule p (initialAt p d) h.stride l

theorem Hole.locks (h : Hole m i) (p : Pivot.Enabled x) (d : First x i) : Last x i := by
  have l : 0<2^(m+1) := Nat.pow_pos (by decide)
  have v := (h.exact p d l).mpr (Nat.dvd_refl _)
  exact (last p ⟨_,l,v⟩).mpr h.missing

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
