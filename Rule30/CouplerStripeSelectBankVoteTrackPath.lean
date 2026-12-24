import Rule30.CouplerStripeSelectBankVoteTrackRide
import Rule30.CouplerStripeSelectBankVoteTrackContact

/-! The token begins at depth fourteen. It alternates
between a free eastward motion and a ride on a westbound pair.
The indices in the relation label spacetime events in the proof. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

inductive Follow (x : Row) : Nat → Nat → Bool → Prop
  | initial {s k : Nat} {a : Bool} (contact : Next x 0 7 false s)
      (trip : Trip x s 7 k a) : Follow x s k a
  | next {s k t j : Nat} {a b : Bool} (previous : Follow x s k a)
      (contact : Next x (s+k) k a t) (trip : Trip x t k j b) : Follow x t j b

variable {x : Row} {m k j n s : Nat} {a b : Bool}

theorem move (h : Rise.At m k a) (f : Rise.Patch x k n)
    (p : Follow x (Rise.pulse m) k a)
    (z : Flow.Link x (Rise.pulse (m+1)) j true b) :
    Follow x (Rise.pulse (m+1)) j b := by
  have r := Rise.input h.1 f
  have u := contactAt h f
  have g := ((collision ..).mp u.reached).1
  exact .next p u (ride z.scan (by have := h.1;omega)
    ((alive r (atTime r _) z.scan).mp g))

theorem extend (f : Rise.Patch x k n) (l : j≤k) : ∃w,Rise.Patch x j w := by
  refine ⟨n+2*(k-j),?_⟩
  intro i p
  apply f
  unfold Flow.site Depth.slot at *
  omega

theorem follow (h : Rise.At m k a) (f : Rise.Patch x k n) :
    Follow x (Rise.pulse m) k a := by
  induction m generalizing k a n with
  | zero =>
    exact .initial (begins (Rise.input h.1 f))
      (ride (Rise.lifted h f).scan (by decide) (by have := h.1;omega))
  | succ m ih =>
    obtain ⟨j,b,g⟩ := Rise.existsAt m
    have v : j≤k := by rcases Rise.order g h with l|⟨l,_,_⟩ <;> omega
    obtain ⟨w,u⟩ := extend f v
    exact move g u (ih g u) (Rise.lifted h f)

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
      obtain ⟨rfl,rfl⟩ := unique y (ride z.scan (by decide) (by have := g.1;omega))
      exact ⟨0,rfl,g⟩
    | @next s k t j a b _ h y ih =>
      obtain ⟨m,rfl,g⟩ := ih
      have e := determined h (contactAt g (Rise.original k 0))
      subst t
      obtain ⟨r,d,u⟩ := Rise.existsAt (m+1)
      have w : k≤r := by rcases Rise.order g u with l|⟨l,_,_⟩ <;> omega
      have z := Rise.lifted u (Rise.original r 0)
      obtain ⟨rfl,rfl⟩ := unique y (ride z.scan (by have := g.1;omega) w)
      exact ⟨m+1,rfl,u⟩
  rintro ⟨m,rfl,g⟩
  exact follow g (Rise.original k 0)

end Rule30.WriteChain.Select.Bank.Vote.Track
