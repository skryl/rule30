import Rule30.CouplerStripeSelectBankDispatchResult

/-! During each higher half-period the same lower path
emits the previously computed program result again. The variable
intermediate dates also repeat exactly. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap)
open Dispatch (atLoad build)
attribute [local irreducible] Carrier.ray Cascade.index Cascade.leave Dispatch.delay
attribute [local irreducible] Dispatch.atLoad Dispatch.build Dispatch.digits

structure Frame (xs : List Op) (n : Nat) (v : Word) (z : Bool) (u : Nat) : Prop where
  trigger : Cascade.Start (build xs n v z) (atLoad xs n) (Dispatch.start xs n 0+u)
  path : ∀i,i≤n →
    Cascade.leave (build xs n v z) (atLoad xs n) (Dispatch.start xs n 0+u) i=
      Dispatch.emits xs n v 0 i+u ∧
    Relay.Fire (build xs n v z) (tap i) (Dispatch.emits xs n v 0 i+u) (Dispatch.output xs n v z i)
  top : Relay.Fire (build xs n v z) (tap n) (Dispatch.emits xs n v 0 n+u) (Gate.follow xs z)

theorem frame (xs : List Op) (n : Nat) (v : Word) (z : Bool) (b : 2≤n)
    (m : Nat) (a : n<m) (u : Nat) (d : interval m ∣ u) : Frame xs n v z u := by
  have y : interval (n+1) ∣ interval m :=
    Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 a)
  obtain ⟨k,rfl⟩ := Nat.dvd_trans y d
  have r (i : Nat) : Dispatch.emits xs n v 0 i+interval (n+1)*k=Dispatch.emits xs n v k i := by
    simp only [Dispatch.emits,Nat.mul_zero,Nat.add_zero]
  have t : Dispatch.start xs n 0+interval (n+1)*k=Dispatch.start xs n k := by
    simp only [Dispatch.start,Nat.mul_zero,Nat.add_zero]
  obtain ⟨p,c⟩ := Dispatch.play xs n v z b k
  refine ⟨by rw [t];exact p,?_,?_⟩
  · intro i l
    rw [t,r]
    exact ⟨(c i l).1,(c i l).2.2⟩
  have e := (c n (Nat.le_refl _)).2.2
  rw [Dispatch.output,Strip.Head.Train.Compare.Order.Bridge.Bank.Relay.slot,
    if_neg (Nat.lt_irrefl n)] at e
  rw [r]
  exact e

end Rule30.WriteChain.Select.Bank.Response
