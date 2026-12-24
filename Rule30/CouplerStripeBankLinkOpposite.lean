import Rule30.CouplerStripeBankLinkStage
import Rule30.CouplerStripeBankLinkClock

/-! Two input orders. If all controls are set, every step preserves the difference. Exactly the same target and schedule then receive opposite physical decisions forever. -/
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

open Strip.Head.Train.Compare.Order.Bridge.Bank (get)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Shield (gate decision)

def enabled (p : Bits) (xs : List Bits) := p.1=true ∧ ∀q∈xs,q.1=true

theorem invert (p : Bits) (xs : List Bits) (r : enabled p xs) (b : Bool) :
    answer p xs (!b)=(!answer p xs b) := by
  induction xs generalizing p b with
  | nil =>
    rw [answer,answer,compute,compute,Pin.step,Pin.step,r.1]
    cases p.2 <;> cases b <;> decide +kernel
  | cons q xs ih =>
    have e : (Pin.step p (!b)).2=(!(Pin.step p b).2) := by
      simp only [Pin.step,r.1]
      cases p.2 <;> cases b <;> decide +kernel
    rw [answer,answer,compute,compute,e]
    exact ih q ⟨r.2 _ (by simp),fun j l => r.2 _ (by simp [l])⟩ _

variable {p : Bits} {xs : List Bits} {d : Nat}

theorem opposite (h : schedule p xs d) (r : enabled p xs) (a b n : Nat)
    (l : a<b) (w : Nat → Bool) :
    let t := duration xs d a b
    let x := machine p xs d a b n w
    let y := machine p xs d b a n w
    Carrier.Agree (-displacement t n) x y ∧
    (∀u : Nat,get x t n u≠get y t n u) ∧
    ∀k : Nat,
      let s := Bridge.Bank.Shield.visit t n w k
      Bridge.Bank.source x s (gate n)≠Bridge.Bank.source y s (gate n) := by
  have e : test b a=(!test a b) := by
    rw [test,test,decide_eq_false (by omega),decide_eq_true (by omega)]
    rfl
  have f := live h a b n w
  have g := live h b a n w
  rw [←sameTime xs d a b b a (Nat.min_comm _ _),e,invert p xs r] at g
  refine ⟨common _ _ _ _ _ _ _ _ _ (Nat.min_comm _ _),?_,?_⟩
  · intro u v
    have z := Bridge.Bank.persist f g u
    rw [v,Bool.xor_self] at z
    exact (show ∀q : Bool,false=(q ^^ !q) → False by decide) _ z
  intro k
  dsimp only
  rw [(Bridge.Bank.Shield.uniform f k).2.1,(Bridge.Bank.Shield.uniform g k).2.1]
  exact (show ∀q j : Bool,(q ^^ j)≠(!q ^^ j) by decide) _ _

end Rule30.WriteChain.Bank.Link
