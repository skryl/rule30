import Rule30.CouplerStripeRiseOffsetResult

/-! The distance between any two clock matches fixes the
shallower marker whenever they differ. If they agree, a seed
marker determined by their separation must be strictly deeper. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {s t m v : Nat} {i j r : Int}

theorem reference (p : Pivot.Enabled x) (z : Visit x (tick s) i) :
    Mismatch x s 0 i := by
  have f := z.first
  have l := f.neg
  have e : i< -14 := by
    by_cases b : -14≤i
    · have u := (fixed (shifted p s) i b).trans (Depth.origin _ _ l)
      exact False.elim (Bool.noConfusion (f.bit.symm.trans u))
    omega
  refine ⟨e,?_⟩
  rw [show frame (Depth.base true) 0=Depth.base true by simp [frame,tick]]
  refine ⟨?_,?_⟩
  · intro j v
    by_cases b : -14≤j
    · exact fixed (shifted p s) _ b
    exact (f.clear j (by omega) (by omega)).trans (Depth.origin true j (by omega)).symm
  intro a
  exact Bool.noConfusion (f.bit.symm.trans (a.trans (Depth.origin true i l)))

theorem compare (p : Pivot.Enabled x) (a : Visit x (tick s) i) (b : Visit x (tick t) j)
    (e : t=s+unit m v) (k : Rank m r) :
    (i<j ↔ i<r ∧ j=r) ∧ (j<i ↔ i=r) ∧ (j=i ↔ r<i) := by
  obtain ⟨u,w,f⟩ := (reference p a).compare p k b e
  omega

theorem distinct (p : Pivot.Enabled x) (a : Visit x (tick s) i)
    (b : Visit x (tick t) j) (l : i<j) : ∃m,Rank m j := by
  by_cases d : s<t
  · obtain ⟨m,v,f⟩ := Track.factor (t-s) (by omega)
    obtain ⟨r,k⟩ := rank m
    have e := compare (v:=v) p a b (by unfold unit;omega) k
    exact ⟨m,by rwa [(e.1.mp l).2]⟩
  have g : t<s := by
    by_cases h : t=s
    · subst t
      have := a.unique b
      omega
    omega
  obtain ⟨m,v,f⟩ := Track.factor (s-t) (by omega)
  obtain ⟨r,k⟩ := rank m
  have e := compare (v:=v) p b a (by unfold unit;omega) k
  exact ⟨m,by rwa [e.2.1.mp l]⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
