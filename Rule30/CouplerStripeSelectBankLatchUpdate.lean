import Rule30.CouplerStripeSelectBankLatchLocal

/-! A true change occurs precisely on a toggle request.
At every request both the old and updated bit, in the same
polarity, occur on individual cells of that very frame. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
attribute [local irreducible] Carrier.ray

variable {x : Row} {s j p t : Nat}

theorem clock (h : Source x s j p) (l : s≤t) :
    state x j (t+1)=(state x j t ^^ toggle x j t) := by
  rw [state,state,old h l,old h (by omega),tick,control h l,Relay.modeStep h l,
    Relay.toggled h l]
  exact (show ∀r q m b : Bool,
    ((!q ^^ (!m && !(r ^^ q))) ^^ !b)=(((!r ^^ m) ^^ b) ^^ (m && (r ^^ q)))
    by decide) _ _ _ _

theorem update (h : Source x s j p) (l : s≤t) :
    state x j (t+1)=
      (majority (ray x (t+1) j) (ray x (t+1) (↑j+2)) (raw (ray x (t+1)) j) ^^ pin t) := by
  rw [clock h l,state,toggle,←vote]
  exact (show ∀a b c : Bool,((a ^^ b) ^^ c)=((a ^^ c) ^^ b) by decide) _ _ _

theorem quiet (h : Source x s j p) (l : s≤t) (e : request x j t=false) :
    state x j (t+1)=state x j t := by
  rw [clock h l,toggle,pulse,←request,e]
  simp

theorem present (h : Source x s j p) (l : s≤t) :
    request x j t=true ↔ Cascade.Stamp x j (t+1) := by
  rw [sense h l,Relay.marker,Cascade.actual h (by omega)]

theorem issued (h : Source x s j p) (l : s≤t) (e : request x j t=true) :
    state x j t=(!ray x (t+1) (↑j+2) ^^ pin t) ∧
    state x j (t+1)=(ray x (t+1) j ^^ pin t) ∧
    Relay.Fire x j (t+1) (state x j (t+1) ^^ pin t) := by
  have a : raw (ray x (t+1)) j=(!ray x (t+1) (↑j+2)) :=
    (show ∀b c : Bool,(b ^^ c)=true → c=(!b) by decide) _ _ e
  have b : state x j (t+1)=(ray x (t+1) j ^^ pin t) := by
    rw [clock h l,toggle,pulse,←request,e,Bool.true_and,state]
    exact (show ∀r q b : Bool,((r ^^ b) ^^ (q ^^ r))=(q ^^ b) by decide) _ _ _
  refine ⟨by rw [state,a],b,?_⟩
  rw [b,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  exact (present h l).mp e

end Rule30.WriteChain.Select.Bank.Latch
