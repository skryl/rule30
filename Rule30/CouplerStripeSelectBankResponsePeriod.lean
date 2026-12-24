import Rule30.CouplerStripeSelectBankResponseEvent

/-! A half-period shift preserves the mode and every event
date relative to the start. Both sampled and emitted values flip,
keeping the same physical operation. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

attribute [local irreducible] Carrier.ray

variable {x : Row} {s j t p : Nat}

theorem aligned (h : Live x s j p) (l : s+p≤t) :
    Relay.mode x j (t+p)=Relay.mode x j t := by
  apply Relay.align h.active l (a:=true)
  intro u a
  exact ⟨h.west u a,(h.active.flips _ a).trans (Bool.xor_true _).symm⟩

theorem periodic (h : Live x s j p) (l : s+p≤t) :
    next x j p (t+p)=next x j p t+p := by
  apply Cascade.unique (Cascade.emits (returns h (by omega : s≤t+p)).1)
  refine Cascade.shifted ?_ (Cascade.emits (returns h (by omega : s≤t)).1)
  intro u b
  have a := aligned h (t:=u-1) (by omega)
  have y := Relay.marker (x:=x) (j:=j) (u:=u-1)
  rw [show u-1+1=u by omega] at y
  rw [Cascade.actual h.active (by omega),Cascade.actual h.active (by omega),
    show u+p=u-1+p+1 by omega,←Relay.marker,a,y]

theorem flips (h : Live x s j p) (l : s+p≤t) :
    out x j p (t+p)=(!out x j p t) := by
  have a := (returns h (by omega : s≤t)).1.1
  rw [out,out,periodic h l,h.active.flips _ (by omega)]

theorem invariant (h : Live x s j p) (l : s+p≤t) :
    changed x j p (t+p)=changed x j p t := by
  rw [changed,changed,flips h l,h.active.flips _ (by omega)]
  exact (show ∀a b : Bool,((!a) ^^ !b)=(a ^^ b) by decide) _ _

theorem again (h : Live x s j p) (l : s+p≤t) (k : Nat) :
    next x j p (t+p*k)=next x j p t+p*k ∧ changed x j p (t+p*k)=changed x j p t := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,periodic h (by omega),invariant h (by omega),ih.1,ih.2,
      Nat.add_assoc]
    exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Select.Bank.Response
