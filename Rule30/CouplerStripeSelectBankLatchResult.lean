import Rule30.CouplerStripeSelectBankLatchInput
import Rule30.CouplerStripeSelectBankLatchTrials

/-! One finite patch gives the same local update rule at
unboundedly many addresses. On any settled prefix it is a
four-phase system with feedback of the current logical bits.
The induced tables can depend on the row. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.Degree (Word parity sameExcept)
open Cascade (index settledAt)
open Gate (Op)
open Dispatch (build atLoad)
attribute [local irreducible] Carrier.ray index

structure Register (x : Row) (s i : Nat) : Prop where
  step : ∀t,due x s i≤t →
    Previous x (index x s i) (interval i) t (stored x s t i) ∧
    Frame x (index x s i) (interval i) t (stored x s t i)
      (instruction x s i (t%4) (stored x s t))
  recurrent : ∀t,settledAt x s i≤t →
    ∃v,t≤v ∧ v<t+interval i ∧ toggle x (index x s i) v=true
  free : ∀t,due x s (i+1)≤t → ∀w r,
    ∃u,t≤u ∧ u<t+interval (i+1) ∧ Trial x s i u (t%4) w r
  allLower : ∃d,d<4 ∧ parity i (effect x s i d)=true ∧
    ∀a,a<i → ∃w z : Word,sameExcept i a w z ∧ w a≠z a ∧
      effect x s i d w≠effect x s i d z ∧
      ∀r t,due x s (i+1)≤t → t%4=d → ∃u v,
        t≤u ∧ u<t+interval (i+1) ∧ t≤v ∧ v<t+interval (i+1) ∧
        Trial x s i u d w r ∧ Trial x s i v d z r ∧
        stored x s (u+1) i≠stored x s (v+1) i

theorem register {x : Row} {s : Nat} (h : Installed x s) (i : Nat) : Register x s i := by
  have g := live h i
  refine ⟨?_,fun _ l => changes g l,fun _ l w r => every h l rfl w r,sensitive h _⟩
  intro t l
  have a : settledAt x s i≤t := by unfold due at l;omega
  exact ⟨storedBefore h l,frame g a rfl (updateAll h a).1⟩

theorem growing (xs : List Op) (n : Nat) (v : Word) (z : Bool) :
    let x := build xs n v z
    let s := atLoad xs n
    ∀i,index x s i+10≤index x s (i+1) ∧ Register x s i := by
  have h := Dispatch.initial xs n v z
  exact fun i => ⟨by unfold index;exact Quartet.spaced h i,register ⟨_,_,_,h⟩ i⟩

end Rule30.WriteChain.Select.Bank.Latch
