import Rule30.CouplerStripeSelectBankResponseEvent

/-! From two successive net changes and one mode bit recover
the actual pulse. A transition in the changes sets the next mode
to zero for either value of the old mode. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

attribute [local irreducible] Carrier.ray

variable {x : Row} {s j t p : Nat}

theorem decode (h : Live x s j p) (l : s≤t) :
    Relay.feed x t j=(changed x j p t ^^ (!Relay.mode x j t && changed x j p (t+1))) := by
  rw [Relay.toggled h.active l]
  cases e : Relay.mode x j t with
  | true => rw [changed,out,direct h l e];simp
  | false =>
    rw [changed,changed,out,out,later h l e]
    exact (show ∀a b c : Bool,(a ^^ b)=((a ^^ c) ^^ (!false && (b ^^ c))) by decide) _ _ _

theorem mode (h : Live x s j p) (l : s≤t) :
    Relay.mode x j (t+1)=(!Relay.mode x j t && !(changed x j p t ^^ changed x j p (t+1))) := by
  rw [Relay.modeStep h.active l,decode h l]
  exact (show ∀m a b : Bool,(!m && !(a ^^ (!m && b)))=(!m && !(a ^^ b)) by decide) _ _ _

theorem reset (h : Live x s j p) (l : s≤t)
    (d : changed x j p t≠changed x j p (t+1)) : Relay.mode x j (t+1)=false := by
  rw [mode h l]
  exact (show ∀a b c : Bool,a≠b → (!c && !(a ^^ b))=false by decide) _ _ _ d

theorem pair (h : Live x s j p) (l : s≤t)
    (a : changed x j p t=changed x j p (t+1))
    (b : changed x j p (t+1)=changed x j p (t+2)) :
    ray x (t+2) j=(ray x t j ^^ changed x j p t) := by
  have c := decode h l
  have e := decode h (t:=t+1) (by omega)
  rw [Relay.toggled h.active l] at c
  rw [Relay.toggled h.active (by omega),mode h l,←b,←a] at e
  rw [←a] at c
  exact (show ∀q r v d m : Bool,
    (q ^^ r)=(d ^^ (!m && d)) →
    (r ^^ v)=(d ^^ (!(!m && !(d ^^ d)) && d)) → v=(q ^^ d) by decide) _ _ _ _ _ c e

end Rule30.WriteChain.Select.Bank.Response
