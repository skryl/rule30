import Rule30.CouplerStripeBankLinkOpposite
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayChain

/-! Both earlier outputs, the initial lower bit and the word result, are free at the meeting. All four pairs remain attainable after the next write and control a third one. -/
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

open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot empty contact joint combine active)

def family (p : Bits) (xs : List Bits) (d a b : Nat) (q r : Bool) : Row :=
  if r then machine p xs d a b 1 (slot empty 0 q) else machine p xs d b a 1 (slot empty 0 q)

variable {p : Bits} {xs : List Bits} {d a b : Nat}

theorem installedBoth (h : schedule p xs d) (l : a<b) (q r : Bool) :
    installed (family p xs d a b q r) (duration xs d a b) 1 (slot empty 0 q)
      (answer p xs r) := by
  cases r with
  | true =>
    rw [family,if_pos rfl]
    have f := live h a b 1 (slot empty 0 q)
    rw [test,decide_eq_true (by omega)] at f
    exact f
  | false =>
    rw [family,if_neg (by decide)]
    have f := live h b a 1 (slot empty 0 q)
    rw [test,decide_eq_false (by omega),←sameTime xs d a b b a (Nat.min_comm _ _)] at f
    exact f

theorem allPairs (h : schedule p xs d) (l : a<b) (g : enabled p xs) (k : Nat) :
    let t := duration xs d a b
    let s := contact t empty k
    joint (combine (s+1) 0 empty) ∧
    ∀i j : Bool,∃q r : Bool,
      let x := family p xs d a b q r
      Carrier.ray x t 30=q ∧ Carrier.ray x t 118=answer p xs r ∧
      Carrier.ray x (s+1) 30=i ∧ Carrier.ray x (s+1) 118=j ∧
      j=(Carrier.ray x s 118 ^^ (q ^^ Bridge.Bank.Shield.decision t 0 empty)) ∧
      active x (s+1) 0 empty i j := by
  let ind (r : Bool) := answer p xs false ^^ r
  have e (r : Bool) : answer p xs (ind r)=r := by
    have u := invert p xs g false
    change answer p xs true=(!answer p xs false) at u
    unfold ind
    cases z : answer p xs false <;> cases r <;> simp [z,u]
  have f : Bridge.Bank.Relay.supplied (fun q r => family p xs d a b q (ind r)) (duration xs d a b) := by
    intro q r
    have z := installedBoth h l q (ind r)
    rw [e] at z
    exact z
  have z := Bridge.Bank.Relay.rerun f k
  refine ⟨z.1,?_⟩
  intro i j
  obtain ⟨q,r,m,n,o⟩ := z.2 i j
  exact ⟨q,ind r,m,n.trans (e _).symm,o⟩

end Rule30.WriteChain.Bank.Link
