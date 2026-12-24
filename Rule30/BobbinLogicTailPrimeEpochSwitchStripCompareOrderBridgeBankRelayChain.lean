import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayInputs

/-! All four pairs of current operands reach the same subsequent
operation. Both can matter. The first write has just changed or
retained the second register on the same run. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
open Carrier (ray)

def chain (f : Bool → Bool → Row) (t k : Nat) :=
  let s := contact t empty k
  joint (combine (s+1) 0 empty) ∧
  ∀a b : Bool,∃q r : Bool,
    let x := f q r
    ray x t 30=q ∧ ray x t 118=r ∧
    ray x (s+1) 30=a ∧ ray x (s+1) 118=b ∧
    b=(ray x s 118 ^^ (q ^^ Shield.decision t 0 empty)) ∧
    active x (s+1) 0 empty a b

theorem rerun {f : Bool → Bool → Row} {t : Nat} (h : supplied f t) (k : Nat) :
    chain f t k := by
  let s := contact t empty k
  have v : t≤s+1 := by unfold s contact Shield.visit;omega
  refine ⟨usesBoth _ _ _,?_⟩
  intro a b
  obtain ⟨q,r,u,z⟩ := covers h (s+1-t) a b
  rw [Nat.add_sub_of_le v] at u z
  have low := (ground (h q r)).2.1
  have high := (h q r).2.1
  rw [Shield.firstRank] at low
  rw [Shield.secondRank] at high
  have g := cascade (ground (h q r)) k
  have eqn := z.symm.trans g.1
  refine ⟨q,r,low,high,u,z,eqn,?_⟩
  change active (f q r) (s+1) 0 empty a b
  rw [←u,eqn]
  exact g.2.2.2

theorem pinsChain (d k : Nat) :
    chain (fun q r => deepRow d 1 (slot empty 0 q) r) (Deep.path Deep.origin d).time k :=
  rerun (pins d) k

theorem comparisonChain (a b : Nat) (l : a<b) (d k : Nat) :
    chain (countInput a b d 0 empty) (route (clockPort a b) d).time k :=
  rerun (counts a b l d) k

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
