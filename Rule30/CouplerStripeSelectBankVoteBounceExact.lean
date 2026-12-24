import Rule30.CouplerStripeSelectBankVoteBounceContact

/-! The thinned flags produce all the original visits
and both answers. The token's short capture phase remains unchanged. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem exactVisit (s k : Nat) (a : Bool) :
    Follow (Depth.base true) s k a ↔ ∃m,s=Rise.pulse m ∧ Rise.At m k a := by
  constructor
  · intro r
    induction r with
    | @initial s k a h y =>
      have e := determined h (begins Pivot.original)
      subst s
      obtain ⟨j,b,g⟩ := Rise.existsAt 0
      have z := Rise.lifted g (Rise.original j 0)
      obtain ⟨rfl,rfl⟩ := Track.unique y (Track.ride z.scan (by decide) (by have := g.1;omega))
      exact ⟨0,rfl,g⟩
    | @next s k t j a b _ h y ih =>
      obtain ⟨m,rfl,g⟩ := ih
      have e := determined h (contactAt g (Rise.original k 0))
      subst t
      obtain ⟨r,d,u⟩ := Rise.existsAt (m+1)
      have w : k≤r := by rcases Rise.order g u with l|⟨l,_,_⟩ <;> omega
      have z := Rise.lifted u (Rise.original r 0)
      obtain ⟨rfl,rfl⟩ := Track.unique y (Track.ride z.scan (by have := g.1;omega) w)
      exact ⟨m+1,rfl,u⟩
  rintro ⟨m,rfl,g⟩
  exact follow g (Rise.original k 0)

def Report (x : Row) (s k : Nat) (a u v : Bool) :=
  Follow x s k a ∧ ∃d,Track.Capture x (s+k) (Track.post k a (s+k)) a u v d

theorem exactReport (s k : Nat) (a u v : Bool) :
    Report (Depth.base true) s k a u v ↔
      (∃m,s=Rise.pulse m ∧ Rise.At m k a) ∧
      u=Rise.first (Depth.base true) s k a ∧
      v=Rise.second (Depth.base true) s k a := by
  rw [←Track.exactReport,Report,Track.Report,exactVisit,Track.exactVisit]

end Rule30.WriteChain.Select.Bank.Vote.Bounce
