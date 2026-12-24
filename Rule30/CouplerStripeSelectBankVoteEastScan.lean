import Rule30.CouplerStripeSelectBankVoteEastFrame

/-! The moving pair finds the first marker, reads the
payload and writes its complement at the same moving address.
All assertions concern the original row with the full input. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

open Carrier (ray)

structure Scan (y : Row) (k : Nat) (a : Bool) : Prop where
  size : 8≤k
  start : Depth.Launch y
  address : Depth.Gap y k a
  early : ∀t : Nat,t<k → Depth.waiting y t=true
  stop : Depth.waiting y k=false
  side : ray y k 1=(!a)
  stored : ∀t : Nat,2≤t → t≤k → ray y t 3=Depth.bit true t
  fetched : ray y k (-1)=Depth.bit (Depth.data y k) k
  written : Depth.data (right y (Depth.finish k a)) k=(!Depth.data y k)
  support : ∃d : Nat,1≤d ∧ d≤4 ∧
    right y (Depth.finish k a) (Depth.slot k+1+↑d)=true

variable {y : Row} {k j : Nat} {a b : Bool}

theorem scan (h : Frame y) (l : 8≤k) (g : Depth.Gap y k a) : Scan y k a := by
  have z := compare h l g
  have r := rays y
  have e : Shared 0 (trim y) (Depth.base true) := fun _ _ => restored h _ (by omega)
  have d : Depth.data y k=Depth.data (trim y) k := r _ (by unfold Depth.slot;omega)
  have same (t : Nat) : Depth.waiting y t=Depth.waiting (trim y) t := by
    rw [Depth.waiting,Depth.waiting,r.after _ _ (by decide),r.after _ _ (by decide)]
  have u : Depth.finish k a≤k+4 := by cases a <;> simp [Depth.finish] <;> omega
  refine ⟨l,tag h,g,?_,(same k).trans z.stop,(r.after _ _ (by decide)).trans z.side,
    fun _ v w => (r.after _ _ (by decide)).trans (z.stored _ v w),?_,?_,?_⟩
  · intro t w
    by_cases p : t=0
    · rw [p,Depth.waiting,ray,ray,Rule30.run,Int.natCast_zero,Int.sub_zero,Int.sub_zero,
        h _ (by decide) (by decide),h _ (by decide) (by decide)]
      decide
    exact (same t).trans (z.early _ (by omega) w)
  · rw [r.after _ _ (by decide),z.fetched,d]
  · rw [d,Depth.data,matchAt _ _ _ (by unfold Depth.slot;omega)]
    exact (Depth.corrected z e (Or.inl (by omega))).trans (Bool.xor_true _)
  obtain ⟨v,p,q,m⟩ := Rise.support z.address e l
  exact ⟨v,p,q,(matchAt _ _ _ (by unfold Depth.slot;omega)).trans m⟩

theorem unique (h : Scan y k a) (g : Scan y j b) : k=j ∧ a=b := by
  have e : k=j := by
    rcases Nat.lt_trichotomy k j with v|v|v
    · exact False.elim (Bool.noConfusion (h.stop.symm.trans (g.early k v)))
    · exact v
    exact False.elim (Bool.noConfusion (g.stop.symm.trans (h.early j v)))
  subst j
  exact ⟨rfl,Bool.not_inj (h.side.symm.trans g.side)⟩

end Rule30.WriteChain.Select.Bank.Vote.East
