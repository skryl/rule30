import Rule30.CouplerStripeSelectBankResponseInput

/-! A repeated sequence of physical updates at the generated
receiver. The earlier program bit and current receiver value recur
on the same unedited orbit. The next sampled receiver value is the
last physically emitted command. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap)
open Cascade (index)
open Dispatch (atLoad build)
attribute [local irreducible] Carrier.ray Cascade.index Dispatch.build Dispatch.atLoad Dispatch.emits

def Chain (xs : List Op) (n : Nat) (v : Word) (m u : Nat) (e z r : Bool) :=
  let x := build xs n v z
  let j := index x (atLoad xs n) m
  let p := interval m
  let a := Gate.follow xs z ^^ e
  ∃i d,i≤1 ∧ 0<d ∧ d≤p ∧ ∀k,
    let shift := p*i+delay p a*k
    let early := Dispatch.emits xs n v 0 n+shift
    let t := atLoad xs n+u+shift
    let result := bitAt r a (k+1)
    early+j+3<t ∧
    Relay.Fire x (tap n) early (Gate.follow xs z) ∧
    ray x t j=bitAt r a k ∧
    result=(ray x t j ^^ (ray x early (tap n) ^^ e)) ∧
    Relay.Emits x j t (t+d) result ∧
    First x j t (delay p a) result ∧
    ray x (t+delay p a) j=result

variable {xs : List Op} {n m u : Nat} {v : Word} {e z : Bool}

theorem chain (g : Uses xs n v m u e z) (r : Bool) : Chain xs n v m u e z r := by
  let p := interval m
  let a := Gate.follow xs z ^^ e
  obtain ⟨i,b,d,f,c,h⟩ := g.control.2 r
  refine ⟨i,d,b,f,c,?_⟩
  intro k
  have y := g.source (p*i+delay p a*k)
    (Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_trans (size p a) (Nat.dvd_mul_right _ _)))
  have j := g.earlier
  have w := h k
  dsimp only at w ⊢
  rw [←Nat.add_assoc (atLoad xs n+u)]
  obtain ⟨l,x,r₁,r₂⟩ := w
  refine ⟨by unfold p a at *;omega,y,x,?_,r₁,?_,r₂⟩
  · rw [x,show ray (build xs n v z) _ (tap n)=Gate.follow xs z from y.1.1,bitAt]
  rw [bitAt,←x]
  exact l.renewed

end Rule30.WriteChain.Select.Bank.Response
