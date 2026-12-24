import Rule30.CouplerStripeSelectBankVoteDepthLoad

/-! There is a fixed seed per initial high bit. Each supports
an unbounded set of distinct recurring addresses. One additional
deep input is optional and preserves that address's entire series. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (Shared)

theorem large (p : Bool) (r : Nat) :
    ∃k a,r+2<k ∧ k≤period (2*r) ∧ Gap (field p (2*r)) k a := by
  obtain ⟨k,a,l,h,g⟩ := beyond p (2*r)
  have y := nearSpot k a
  exact ⟨k,a,by omega,l,g⟩

theorem unbounded (p : Bool) (r : Nat) :
    ∃k a b,r+2<k ∧ Series (base p) p (2*r) k a b ∧
      ∀x : Row,Shared (slot k+1) x (base p) → Series x p (2*r) k a b := by
  obtain ⟨k,a,u,l,g⟩ := large p r
  exact ⟨k,a,_,u,series l g (fun _ _ => rfl),fun _ s => series l g s⟩

theorem input (p : Bool) (r : Nat) :
    ∃k a b,r+2<k ∧ ∀v : Bool,Series (load p k v) p (2*r) k a b := by
  obtain ⟨k,a,b,u,_,f⟩ := unbounded p r
  exact ⟨k,a,b,u,fun v => f _ (preserved p k v)⟩

end Rule30.WriteChain.Select.Bank.Vote.Depth
