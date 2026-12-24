import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleSend
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailContact

/-! The newly computed output actually crosses 183 right-moving
edges with the same zero XOR mask for all eight input rows. On
arrival the old target is the independent third operand. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
open Carrier (ray)
open Rail (Contact)
open Trio (bit)

theorem flight (q r s : Bool) (k : Nat) :
    Contact (device q r s) 32 400 (depart k) 183 (farBit q r) s false := by
  have a : Trio.bit (device q r s) 32 (depart k)=farBit q r :=
    (sent q r s k).2.2.trans (splitPair q r s k).2.2.1
  have g := signals q r s k 0 (by decide)
  have b : Trio.bit (device q r s) 400 (depart k+183)=s := by
    rw [(align k).2]
    exact (target q r s k).1
  have c : source (device q r s) (depart k+183) 400=(farBit q r ^^ false) := by
    rw [(align k).2,Bool.xor_false]
    exact g.1
  have z : ray (device q r s) (depart k+183) (↑(400:Nat)-1)=false := by
    rw [(align k).2]
    exact g.2
  obtain ⟨m,w⟩ := Rail.transfer (by decide : 400=32+2*183+2) a z b c
  refine ⟨⟨a,b,c⟩,z,m,?_,w⟩
  rw [(align k).2,Bool.xor_false]
  exact (results q r s k).1

theorem choices (k : Nat) (a b : Bool) :
    Contact (device false a b) 32 400 (depart k) 183 a b false ∧
    get false a b 400 (visit k+1)=(b ^^ a) ∧ get false a b 400 (visit k+3)=b ∧
    get true a b 400 (visit k+1)=b ∧ get true a b 400 (visit k+3)=(b ^^ a) := by
  refine ⟨?_,?_⟩
  · simpa [farBit] using flight false a b k
  rw [(results false a b k).1,(results false a b k).2.2.1,
    (results true a b k).1,(results true a b k).2.2.1]
  simp [nearBit,farBit]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
