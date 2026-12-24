import Rule30.CouplerStripeSelectBankVoteEastLoad

/-! At an advancing step the two cells reached by the
previous answers are the first two candidate markers. Their OR
chooses the adjacent write and actually flips its target. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x y : Row} {j k n r u s : Nat} {a b c : Bool}

theorem candidate (v : Visit x s r b) (l : k<r)
    (f : Patch x y k n) (z : Link y s u c) :
    k<u ∧ (u=k+1 ↔ Rise.test y s k=true) := by
  have g := z.scan.address
  have p := Flow.outside f
  have e := Depth.nearSpot r b
  have w := Depth.nearSpot u c
  have m := g.mark
  have t : k<u := by
    by_cases b : k<u
    · exact b
    rw [p.after s _ (by unfold Depth.slot;omega),
      v.gap.clear _ (by omega) (by have := g.size;omega)] at m
    contradiction
  refine ⟨t,?_⟩
  unfold Rise.test Rise.primary Rise.secondary
  constructor
  · intro q
    subst u
    cases c
    · rw [show Depth.slot k-1=Depth.spot (k+1) false by
        simp [Depth.slot,Depth.spot];omega,m,Bool.or_true]
    rw [show Depth.slot k=Depth.spot (k+1) true by
      simp [Depth.slot,Depth.spot];omega,m,Bool.true_or]
  intro q
  by_cases d : u=k+1
  · exact d
  rw [g.clear _ (by unfold Depth.slot;omega) (by unfold Depth.slot;omega),
    g.clear _ (by unfold Depth.slot;omega) (by unfold Depth.slot;omega)] at q
  contradiction

theorem applied (z : Link y s (k+1) c) (e : Rise.test y s k=true) :
    Rise.first y s (k+1) c=Rise.target y (s+1) k := by
  rw [Rise.instant,e,z.answer,Bool.xor_true,Depth.data,Rise.target,
    show Depth.slot (k+1)=Depth.slot k-2 by unfold Depth.slot;omega]

theorem signs (x : Row) (s k : Nat) (a : Bool) :
    ∃p q,∀y n,Patch x y k n →
      Rise.test y (s+s) k=Rise.signal y s k a p q := by
  obtain ⟨w,f,t,v⟩ := Flow.setTwo x (Depth.slot k) (s+s) false false
  exact ⟨_,_,fun _ _ g => Rise.signed (agree g f) v t s a⟩

end Rule30.WriteChain.Select.Bank.Vote.East
