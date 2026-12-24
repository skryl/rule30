import Rule30.CouplerStripeSelectBankVoteBounceFlag

/-! The same local contact test now receives only
the thinned flags. Every accepted first contact in the original
proof survives, through the selected rank of each input test. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Next (x : Row) (u k : Nat) (a : Bool) (s : Nat) : Prop where
  after : u<s+k
  reached : Meet x k a (s+k)
  first : ∀t : Nat,u<t → t<s+k → ¬Meet x k a t

variable {x : Row} {u k m j n s t : Nat} {a b : Bool}

theorem retained (h : Track.Next x u k a s) (g : Emit x s) : Next x u k a s :=
  ⟨h.after,received g h.reached,fun _ l r f => h.first _ l r (witness f)⟩

theorem determined (h : Next x u k a s) (g : Next x u k a t) : s=t := by
  by_cases l : s<t
  · exact False.elim (g.first _ h.after (by omega) h.reached)
  by_cases r : t<s
  · exact False.elim (h.first _ g.after (by omega) g.reached)
  omega

theorem begins (h : Pivot.Enabled x) : Next x 0 7 false (Rise.pulse 0) :=
  retained (Track.begins h) (start h)

theorem contactAt (h : Rise.At m k a) (f : Rise.Patch x k n) :
    Next x (Rise.pulse m+k) k a (Rise.pulse (m+1)) :=
  retained (Track.contactAt h f) ((exactLaunch (Rise.input h.1 f) _).mpr ⟨_,rfl⟩)

inductive Follow (x : Row) : Nat → Nat → Bool → Prop
  | initial {s k : Nat} {a : Bool} (contact : Next x 0 7 false s)
      (trip : Track.Trip x s 7 k a) : Follow x s k a
  | next {s k t j : Nat} {a b : Bool} (previous : Follow x s k a)
      (contact : Next x (s+k) k a t) (trip : Track.Trip x t k j b) : Follow x t j b

theorem move (h : Rise.At m k a) (f : Rise.Patch x k n)
    (p : Follow x (Rise.pulse m) k a)
    (z : Flow.Link x (Rise.pulse (m+1)) j true b) :
    Follow x (Rise.pulse (m+1)) j b :=
  .next p (contactAt h f) (Track.passage h f z).ride

theorem follow (h : Rise.At m k a) (f : Rise.Patch x k n) :
    Follow x (Rise.pulse m) k a := by
  induction m generalizing k a n with
  | zero =>
    exact .initial (begins (Rise.input h.1 f))
      (Track.ride (Rise.lifted h f).scan (by decide) (by have := h.1;omega))
  | succ m ih =>
    obtain ⟨j,b,g⟩ := Rise.existsAt m
    have v : j≤k := by rcases Rise.order g h with l|⟨l,_,_⟩ <;> omega
    obtain ⟨w,u⟩ := Track.extend f v
    exact move g u (ih g u) (Rise.lifted h f)

end Rule30.WriteChain.Select.Bank.Vote.Bounce
