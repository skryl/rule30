import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRank

/-! Recheck the first 183-tick flight on the phase encoding.
Knowing the departure and arrival is enough to prove its
characteristic mask, even though the intervening cells need
not agree with the literal-pin circuit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Carrier (ray)
open Rail (Contact)

theorem launch (r s : Bool) (k : Nat) :
    Trio.bit (layout r s) 29 (start k)=r ∧
    Contact (layout r s) 32 400 (depart k) 183 r s false ∧
    Trio.bit (layout r s) 400 (visit k+1)=(s ^^ r) := by
  obtain ⟨y,q,_⟩ := choices k r s
  have t : 522≤depart k+183 := by rw [(align k).2];unfold visit;omega
  have f := late r s _ t
  have a : Trio.bit (layout r s) 32 (depart k)=r :=
    (early r s (depart k) (by unfold depart start;omega) _ (by decide)).trans y.values.1
  have b : Trio.bit (layout r s) 400 (depart k+183)=s := (f _ (by decide)).trans y.values.2.1
  have c : source (layout r s) (depart k+183) 400=(r ^^ false) :=
    (f _ (by decide)).trans y.values.2.2
  have z : ray (layout r s) (depart k+183) (↑(400:Nat)-1)=false :=
    (f _ (by decide)).trans y.zero
  have e : Trio.bit (layout r s) 400 (visit k+1)=(s ^^ r) :=
    (late r s (visit k+1) (by unfold visit;omega) _ (by decide)).trans q
  obtain ⟨m,w⟩ := Rail.transfer (by decide : 400=32+2*183+2) a z b c
  refine ⟨?_,⟨⟨a,b,c⟩,z,m,?_,w⟩,e⟩
  · have v : get false r s 29 (start k)=r := by
      rw [(splitPair false r s k).2.2.1]
      simp [farBit]
    exact (early r s (start k) (by unfold start;omega) _ (by decide)).trans v
  rw [(align k).2,Bool.xor_false]
  exact e

theorem latchAt (r s : Bool) (k : Nat) :
    Trio.bit (layout r s) 403 (visit k+3)=(r && (!s)) ∧
    Trio.bit (layout r s) 403 (visit k+5)=(s && r) := by
  obtain ⟨a,b⟩ := outputs false r s k
  simp only [Bool.false_xor] at b
  have f : (false == s)=(!s) := by cases s <;> decide
  rw [f] at a
  exact ⟨(late _ _ _ (show 522≤visit k+3 by unfold visit;omega) _ (by decide)).trans a,
    (late _ _ _ (show 522≤visit k+5 by unfold visit;omega) _ (by decide)).trans b⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
