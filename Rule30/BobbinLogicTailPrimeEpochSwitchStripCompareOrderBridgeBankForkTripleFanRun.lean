import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanLoad

/-! The same launch, flight and write work on all eight rows.
In particular the new target is its separately loaded old value
XOR the two-control test, then the entire operation returns on
the next complementary prior value. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Carrier (ray)
open Rail (Contact)

variable {x : Row} {n e u t i j d : Nat} {q w r s : Bool}

theorem delayed {a : Bool} (g : Contact x i j (t+u) d q r a) :
    Contact (ray x t) i j u d q r a := by
  obtain ⟨b,z,m,c,y⟩ := g
  constructor <;>
    simp only [Rail.inputs,Rail.through,Trio.bit,source,←Carrier.add,←Nat.add_assoc] at * <;>
    assumption

theorem delayGate (g : Gate x n (u+t) e q w) : Gate (ray x t) n u e q w := by
  rw [Nat.add_comm u t] at g
  obtain ⟨b,z,m,c,y⟩ := g
  constructor
  · rw [Trio.bit,←Carrier.add];exact b
  · apply delayed
    rw [Trio.bit,←Carrier.add,←Nat.add_assoc,←Nat.add_assoc]
    exact z
  · rw [source,←Carrier.add,←Nat.add_assoc];exact m
  · simp only [Trio.bit,←Carrier.add,←Nat.add_assoc];exact c
  simp only [Trio.bit,←Carrier.add,←Nat.add_assoc]
  exact y

theorem eight (n : Nat) :
    ∃f g a m : Bool,∃e : Nat,e<96 ∧ ∀r s c : Bool,∀k : Nat,
      Gate (load n r s c) n (send n+width n*k) e
        (m ^^ (r ^^ s)) (Trio.test f g a r s) := by
  obtain ⟨f,g,a,m,e,z,y⟩ := series n
  refine ⟨f,g,a,m,e,z,?_⟩
  intro r s c k
  rw [load]
  split
  · exact y r s k
  apply delayGate
  rw [Nat.add_assoc,←Nat.mul_succ]
  exact y r s (k+1)

theorem update (n : Nat) :
    ∃f g a : Bool,∀r s c : Bool,
      Trio.bit (load n r s c) (site n) (arrive n)=c ∧
      Trio.bit (load n r s c) (site n) (arrive n+1)=(c ^^ Trio.test f g a r s) ∧
      Trio.bit (load n r s c) (site n) (arrive n+width n)=(!c) := by
  obtain ⟨f,g,a,_,_,_,y⟩ := eight n
  refine ⟨f,g,a,?_⟩
  intro r s c
  have k := y r s c 0
  rw [Nat.mul_zero,Nat.add_zero] at k
  have b := prepared n r s c
  exact ⟨b,k.changed.trans (congrArg (· ^^ Trio.test f g a r s) b),
    k.again.trans (congrArg (!·) b)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
