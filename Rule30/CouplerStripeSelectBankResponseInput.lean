import Rule30.CouplerStripeSelectBankResponseSend
import Rule30.CouplerStripeSelectBankResponseSource
import Rule30.CouplerStripeSelectBankResponseOperation

/-! The same two rows serve every higher rank. A common
observation date distinguishes the two possible input values and
recurs with the lower program result already emitted on each run. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap)
open Cascade (index)
open Dispatch (atLoad build)
attribute [local irreducible] Carrier.ray Cascade.index Dispatch.build Dispatch.atLoad Dispatch.emits

def firstDate (xs : List Op) (n : Nat) (v : Word) (m bound : Nat) :=
  let s := atLoad xs n
  let x := build xs n v false
  let y := build xs n v true
  let j := max (index x s m) (index y s m)
  max (ready x y s s m) (bound+Dispatch.emits xs n v 0 n+j+4)

structure Uses (xs : List Op) (n : Nat) (v : Word) (m u : Nat) (e z : Bool) : Prop where
  earlier : Dispatch.emits xs n v 0 n+index (build xs n v z) (atLoad xs n) m+3<atLoad xs n+u
  source : ∀d,interval m ∣ d →
    Relay.Fire (build xs n v z) (tap n) (Dispatch.emits xs n v 0 n+d) (Gate.follow xs z)
  word : 2≤n → ∀d,interval m ∣ d → Frame xs n v z d
  control : Operation (build xs n v z) (atLoad xs n) m u (Gate.follow xs z ^^ e)

theorem paired (xs : List Op) (n : Nat) (v : Word) (m bound : Nat) (l : n<m)
    (a : Gate.follow xs false≠Gate.follow xs true) :
    ∃u e,bound≤u ∧ firstDate xs n v m bound≤u ∧ u<firstDate xs n v m bound+interval m ∧
      ∀z,Uses xs n v m u e z := by
  have c := program (Dispatch.initial xs n v) l a
    (u:=firstDate xs n v m bound) (Nat.le_max_left _ _)
  obtain ⟨u,k,b,d,g⟩ := c
  have y := b
  unfold firstDate at y
  dsimp only at y
  refine ⟨u,k,by omega,b,d,fun z => ⟨?_,send xs n v z m l,fun h => frame xs n v z h m l,g z⟩⟩
  cases z <;> omega

end Rule30.WriteChain.Select.Bank.Response
