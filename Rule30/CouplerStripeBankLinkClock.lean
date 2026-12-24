import Rule30.CouplerStripeBankLinkProgram

/-! The control at a fixed downstream target repeats for every arrival. An arbitrary lower word remains installed. Still farther live gates exist without a rank bound. -/
namespace Rule30.WriteChain.Bank.Link
open Duplex (Bits)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
open Pin (compute span elapsed tape)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge (line site)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Strip.Head.Train.Compare.Order.Bridge.Bank (get dest independentGate)

variable {p : Bits} {xs : List Bits} {d : Nat}

theorem recovered (h : schedule p xs d) (a b n : Nat) (w : Nat → Bool) :
    let t := duration xs d a b
    let y := machine p xs d a b n w
    (∀i : Nat,i<n → Carrier.ray y t (tap i)=w i) ∧
    Carrier.ray y t (tap n)=answer p xs (test a b) ∧
    (∀u : Nat,Carrier.ray y (t+u+1) (↑(tap n)+2)=(!get y t n u)) ∧
    Bridge.Bank.Shield.effect y t n w (answer p xs (test a b)) ∧
    ∀j s : Nat,∃m v : Nat,n<m ∧ j<dest y t m ∧ s≤v ∧
      independentGate y (tap n) (dest y t m) (Bridge.Bank.span n) (Bridge.Bank.span m) v := by
  have g := live h a b n w
  exact ⟨Bridge.Bank.lower g,g.2.1,Bridge.Bank.readEach g,
    Bridge.Bank.Shield.uniform g,Bridge.Bank.everyRank g⟩

theorem persistent (h : schedule p xs d) (a b a' b' n : Nat) (w : Nat → Bool)
    (l : min a b=min a' b') (u : Nat) :
    let t := duration xs d a b
    let x := machine p xs d a b n w
    let y := machine p xs d a' b' n w
    (get x t n u ^^ get y t n u)=(answer p xs (test a b) ^^ answer p xs (test a' b')) := by
  have g := live h a' b' n w
  rw [←sameTime xs d a b a' b' l] at g
  exact Bridge.Bank.persist (live h _ _ _ _) g _

theorem firstClock (h : schedule p xs d) (a b : Nat) (w : Nat → Bool) (k : Nat) :
    let t := duration xs d a b
    let x := machine p xs d a b 0 w
    let s := Bridge.Bank.Shield.visit t 0 w k
    let z := answer p xs (test a b) ^^ Bridge.Bank.Shield.decision t 0 w
    t+1632+8*k≤s ∧ s<t+1640+8*k ∧
      Carrier.ray x s 117=false ∧ Carrier.ray x s 116=z ∧
      Carrier.ray x (s+1) 118=(Carrier.ray x s 118 ^^ z) ∧
      Carrier.ray x (s+8) 118=(!Carrier.ray x s 118) :=
  Bridge.Bank.Shield.firstPair (live h _ _ _ _) _

end Rule30.WriteChain.Bank.Link
