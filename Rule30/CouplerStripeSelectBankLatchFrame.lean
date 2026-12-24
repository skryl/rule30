import Rule30.CouplerStripeSelectBankLatchReuse

/-! One step includes both raw operand cells on enabled
frames and the actual next use of the emitted bit. Idle and enabled
hold remain distinct operations. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Response (Live)
attribute [local irreducible] Carrier.ray

structure Frame (x : Row) (j p t : Nat) (r : Bool) (a : Bool × Bool) : Prop where
  initial : state x j t=r
  code : action x j t=a
  written : state x j (t+1)=(r ^^ a.2)
  valid : a.2=true → a.1=true
  enabled : a.1=true ↔ Cascade.Stamp x j (t+1)
  old : a.1=true → (!ray x (t+1) (↑j+2) ^^ pin t)=r
  output : a.1=true → Relay.Fire x j (t+1) ((r ^^ a.2) ^^ pin t)
  next : a.1=true → ∃u,u≤t+p ∧ Transfer x j t u

variable {x : Row} {s j p t : Nat} {r : Bool} {a : Bool × Bool}

theorem frame (h : Live x s j p) (l : s+p≤t)
    (b : state x j t=r) (c : action x j t=a) :
    Frame x j p t r a := by
  subst r a
  have k : s≤t := by omega
  refine ⟨rfl,rfl,clock h.active k,fun d => requires d,present h.active k,
    fun e => (issued h.active k e).1.symm,fun e => ?_,fresh h l⟩
  change Relay.Fire x j (t+1) ((state x j t ^^ toggle x j t) ^^ pin t)
  rw [←clock h.active k]
  exact (issued h.active k e).2.2

theorem independent (h : Live x s j p) (l : s+p≤t) (k : Nat) (r : Bool) :
    ∃i,(i=k ∨ i=k+1) ∧ Frame x j p (t+p*i) r (action x j t) := by
  obtain ⟨i,b,a,c⟩ := values h l k r
  exact ⟨i,b,frame h (by omega) a c⟩

end Rule30.WriteChain.Select.Bank.Latch
