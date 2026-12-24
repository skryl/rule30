import Rule30.CouplerStripeBankGateStable

/-! Toggling R can make S persist permanently at a fixed rank. For Q low this happens after both R choices have become identical at and west of the original R ray. -/
namespace Rule30.WriteChain.Bank.Gate
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open ForkCheck
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {q : Bool} {u : Nat}

theorem masked (e : computedPair q false=true) (l : 310000≤u) :
    Agree 214124 (ray (pins q false false) u) (ray (pins q false true) u) := by
  obtain ⟨h,a⟩ := setup e
  apply Fork.common _ l
  intro i k
  by_cases b : i=214124
  · subst i
    rw [(h false).before,(h true).before,answer,answer,Bool.false_and,Bool.false_and]
  exact a i (by omega)

theorem selected (e : computedPair q true=true) (l : 310000≤u) :
    Fork.Address (pins q true false) (pins q true true) u 214124 := by
  obtain ⟨h,a⟩ := setup e
  apply Fork.permanent _ (h false).cycle (h true).cycle (by decide) l
  refine ⟨a,?_⟩
  rw [(h false).before,(h true).before]
  cases q <;> decide

theorem controls (e : ∀q r,computedPair q r=true) (q : Bool) (l : 310000≤u) :
    (∀s,Agree 118 (ray (pins false false s) u) (ray (pins false true s) u)) ∧
    Agree 214124 (ray (pins q false false) u) (ray (pins q false true) u) ∧
    Fork.Address (pins q true false) (pins q true true) u 214124 :=
  ⟨fun s => localErase s _ (by omega),masked (e _ _) l,selected (e _ _) l⟩

end Rule30.WriteChain.Bank.Gate
