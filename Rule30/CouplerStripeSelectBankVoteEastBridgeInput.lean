import Rule30.CouplerStripeSelectBankVoteEastBridgePulse

/-! For the last pair one can change only three initial
bits to set both earlier computed values and the target at the
receiver. Both handoff dates are unchanged throughout this test. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x y : Row} {j i n : Nat} {p q : Point}

theorem pairInput (x : Row) (j : Nat) (p : Point) (i t : Nat) (a b c : Bool) :
    ∃y,Flow.Patch y x (place p i) 3 ∧ output y j p i=a ∧
      output y j p (i+1)=b ∧ right y t (place p i-2)=c := by
  obtain ⟨w,f,v⟩ := Flow.setOne x (place p i) (date x j p i) a
  obtain ⟨u,g,z⟩ := Flow.setOne w (place p (i+1)) (date w j p (i+1)) b
  obtain ⟨y,h,r⟩ := Flow.setOne u (place p i-2) t c
  have e : place p (i+1)=place p i-1 := Flow.nextSite _ _
  have s : Shared (place p i+1) w x := fun k l => f k (by omega)
  have m : Shared (place p i) y w := fun k l => (h k (by omega)).trans (g k (by omega))
  have o : Shared (place p (i+1)+1) u w := fun k l => g k (by omega)
  have d : Shared (place p (i+1)) y u := fun k l => h k (by omega)
  have first : output w j p i=a := by rw [read,sameDate s,v]
  have second : output u j p (i+1)=b := by rw [read,sameDate o,z]
  refine ⟨y,?_,?_,?_,r⟩
  · intro k l
    unfold Flow.site at l
    exact (h k (by omega)).trans ((g k (by omega)).trans (f k (by omega)))
  · exact (Flow.equalOutput m _ _ _ (Int.le_refl _)).trans first
  exact (Flow.equalOutput d _ _ _ (Int.le_refl _)).trans second

theorem sameSchedule (s : Shared (place p n+1) y x) (j : Nat) :
    Before y x j p n ∧ ∀k : Nat,k≤n+1 → date y j p k=date x j p k := by
  refine ⟨(before (p:=p) ?_ j n).mpr s,fun k l => ?_⟩
  · exact fun i e => s i (by unfold place Flow.site;omega)
  exact Flow.equalDate s _ _ _ (by unfold place Flow.site;omega)

theorem patched {d : Nat} (g : Flow.Patch y x (place p (pair p q)) d) :
    Patch x y p.slot (pair p q+d) := by
  intro i l
  exact g _ (by unfold place Flow.site at *;omega)

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
