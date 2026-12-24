import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRoutes

/-! The computed third register remains independent of every
preceding ray. It undergoes more updates, but the two choices
of old target never merge, even between the sampled gates. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (Agree ray)

def answer (a b z : Bool) (k : Nat) :=
  Trio.bit (Packed.encode a b z) 87867 (Packed.arrival k+1)

theorem computed (a b z : Bool) (k : Nat) : answer a b z k=(Packed.prior z k ^^ (a && b)) :=
  (Packed.exactGate a b z k).2.2.2.2.2

theorem lower (a b : Bool) (u : Nat) (l : 176768≤u) :
    Agree 87866 (ray (Packed.encode a b false) u) (ray (Packed.encode a b true) u) := by
  change Agree 87866 (ray (layout a (!b)) u) (ray (ray (layout a (!b)) 16) u)
  rw [←Carrier.add,Nat.add_comm,layout,Phase.Arc.atTime,Phase.Arc.atTime,
    show u+16+Phase.Arc.delay 4 a (!b)=u+Phase.Arc.delay 4 a (!b)+16 by omega]
  exact fun j h => (Packed.prefixCycle.later
    (show 176768≤u+Phase.Arc.delay 4 a (!b) by omega) _ h).symm

theorem survives (a b : Bool) (u : Nat) (l : 176768≤u) :
    Address (Packed.encode a b false) (Packed.encode a b true) u 87867 := by
  apply Fork.before (lower a b u l) (show u≤Packed.arrival u by unfold Packed.arrival;omega)
  have f : Trio.bit (Packed.encode a b false) 87867 (Packed.arrival u)=Packed.prior true u :=
    (Packed.receives a (!b) true u).2.2
  have g : Trio.bit (Packed.encode a b true) 87867 (Packed.arrival u)=Packed.prior false u :=
    (Packed.receives a (!b) false u).2.2
  change Trio.bit _ 87867 _≠Trio.bit _ 87867 _
  rw [f,g,Packed.prior,Packed.prior]
  exact (show ∀x : Bool,(true ^^ x)≠(false ^^ x) by decide) _

def correction (a b : Bool) (k u : Nat) :=
  answer a b false k ^^ Trio.bit (Packed.encode a b false) 87867 u

theorem retained (a b z : Bool) (k u : Nat) (l : Packed.arrival k+1≤u) :
    Trio.bit (Packed.encode a b z) 87867 u=(answer a b z k ^^ correction a b k u) := by
  have g := survives a b u (by unfold Packed.arrival at l;omega)
  have y : Trio.bit (Packed.encode a b false) 87867 u≠Trio.bit (Packed.encode a b true) 87867 u := g.2
  rw [correction,computed,computed,Packed.prior,Packed.prior]
  cases z
  · rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  exact (show ∀w z p q : Bool,p≠q →
    q=(true ^^ w ^^ z ^^ (false ^^ w ^^ z ^^ p)) by decide) _ _ _ _ y

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
