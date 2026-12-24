import Rule30.CouplerStripeSelectBankLatchCell

/-! The enable and toggle are computed from a single row.
They coincide with the marker and the masked incoming pulse on
each active register, without knowing the period. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
attribute [local irreducible] Carrier.ray

variable {x : Row} {s j p t : Nat}

theorem sense (h : Source x s j p) (l : s≤t) :
    request x j t=Relay.mode x j t := by
  have a := Select.Bank.next h l
  rw [request,enabled,raw,h.read l]
  apply Bool.eq_iff_iff.mpr
  rw [Relay.marker,a]
  unfold flag address memory
  exact (show ∀b c d : Bool,((!b ^^ (c || (!b && d)))=true ↔
    (c,d)≠(false,true) ∧ b=c) by decide) _ _ _

theorem old (h : Source x s j p) (l : s≤t) :
    raw (ray x (t+1)) j=(!ray x t j ^^ Relay.mode x j t) := by
  rw [←sense h l,request,enabled,h.read l]
  exact (show ∀a b : Bool,b=(a ^^ (a ^^ b)) by decide) _ _

theorem control (h : Source x s j p) (l : s≤t) :
    toggle x j t=(Relay.mode x j t && Relay.feed x t j) := by
  have a := sense h l
  rw [toggle,pulse,←request,a,old h l,Relay.toggled h l]
  exact (show ∀m q r : Bool,(m && (r ^^ (!q ^^ m)))=(m && (q ^^ r)) by decide) _ _ _

theorem signal (h : Source x s j p) (l : s≤t) :
    action x j t=(Relay.mode x j t,Relay.mode x j t && Relay.feed x t j) := by
  rw [action,sense h l,control h l]

end Rule30.WriteChain.Select.Bank.Latch
