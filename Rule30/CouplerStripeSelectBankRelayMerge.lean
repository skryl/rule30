import Rule30.CouplerStripeSelectBankRelayStream

/-! On successive launches the two intermediate 01 markers are
distinct. The final pair of emissions coincide precisely for a
launch with both lower bits set. Their values then agree. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] Carrier.ray
open Carrier (ray)
open Rule30.WriteChain.Bank.ClockLoad (digits stride)

variable {x : Row} {s t : Nat} {a b c : Bool}

theorem following (g : Board x s) (l : s+31≤t) (r : Route x t a b c) :
    Route x (t+4) (!a) (b ^^ a) (c ^^ (a && b)) := by
  have e := (phase g (by omega)).mp r.trigger
  have p : feed x (t+4) 30=true := (phase g (by omega)).mpr (by omega)
  obtain ⟨d,y,z,w⟩ := every g (by omega) p
  have h := (g.clock (t+1) (by omega)).2
  rw [←Carrier.add,show t+1+4=t+4+1 by omega,w.inputs,r.inputs,
    show (t+1)%4=0 by omega,stride] at h
  change (d,y,z)=(!a,b ^^ a,c ^^ (a && b)) at h
  rcases Prod.mk.inj h with ⟨rfl,k⟩
  rcases Prod.mk.inj k with ⟨rfl,rfl⟩
  exact w

theorem separation (a b c : Bool) :
    first a<4+first (!a) ∧ second a b≤4+second (!a) (b ^^ a) ∧
    (second a b=4+second (!a) (b ^^ a) ↔ a=true ∧ b=true) ∧
    (second a b=4+second (!a) (b ^^ a) →
      answer a b c=answer (!a) (b ^^ a) (c ^^ (a && b))) := by
  decide +revert +kernel

theorem merged (g : Board x s) (l : s+31≤t) (r : Route x t true true c) :
    let u := t+second true true
    Emits x 214124 (t+receive true) u (!c) ∧
      Emits x 214124 (t+4+receive false) u (!c) := by
  have h := following g l r
  have a := r.final
  have b := h.final
  have d (c : Bool) : answer true true c=(!c) ∧
      answer false false (c ^^ true)=(!c) := by cases c <;> decide
  rw [(d c).1] at a
  change Emits x 214124 (t+4+receive false) (t+4+second false false)
    (answer false false (c ^^ true)) at b
  rw [(d c).2,show t+4+second false false=t+second true true by
    have u := (separation true true c).2.2.1.mpr ⟨rfl,rfl⟩
    change second true true=4+second false false at u
    omega] at b
  exact ⟨a,b⟩

end Rule30.WriteChain.Select.Bank.Relay
