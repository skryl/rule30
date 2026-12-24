import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleWrite

/-! Read the routed bit into a fresh cell at 32 before departure.
The old cell there carries NOT R. Both are real operands of the
same local Rule 30 update. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
open Carrier (ray)
open Clock (Returns)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def start (k : Nat) := 332+16*k
def depart (k : Nat) := start k+7

theorem align (k : Nat) : start k=tick (37+2*k) ∧ depart k+183=visit k := by
  unfold depart start tick visit
  omega

theorem splitPair (q r s : Bool) (k : Nat) :
    get q r s 3 (start k)=q ∧ get q r s 8 (start k)=nearBit q r ∧
    get q r s 29 (start k)=farBit q r ∧ get q r s 29 (start k+3)=r := by
  rw [(align k).1]
  obtain ⟨a,b,c⟩ := route q r s (37+2*k)
  have v : 36≤tick (37+2*k)+3 := by unfold tick;omega
  exact ⟨a,b,c,(joined q r s v _ (by decide : (29:Int)≤29)).trans
    (merge q r (37+2*k)).2.1⟩

private theorem early (q r s : Bool) : Returns (device q r s) 32 40 8 := by
  have g : word (program q r s) (40+8) 33=word (program q r s) 40 33 := by
    cases q <;> cases r <;> cases s <;> decide +kernel
  exact returns g

private theorem small (q r s : Bool) (k i v : Nat) (l : i≤32) :
    get q r s i (start k+v)=(evolve (program q r s) (44+v)).testBit i := by
  rw [get,start,show 332+16*k+v=44+v+8*(36+2*k) by omega,←atRay]
  exact (((early q r s).later (show 40≤44+v by omega)).times (36+2*k)) _ (by omega)

theorem operands (q r s : Bool) (k : Nat) :
    get q r s 29 (start k+5)=farBit q r ∧ get q r s 30 (start k+5)=true ∧
    get q r s 30 (start k+6)=true ∧ get q r s 32 (start k+6)=(!r) := by
  rw [small _ _ _ _ _ _ (by decide),small _ _ _ _ _ _ (by decide),
    small _ _ _ _ _ _ (by decide),small _ _ _ _ _ _ (by decide)]
  cases q <;> cases r <;> cases s <;> decide +kernel

theorem sent (q r s : Bool) (k : Nat) :
    get q r s 31 (start k+6)=(!farBit q r) ∧
    get q r s 32 (depart k)=(farBit q r && r) ∧
    get q r s 32 (depart k)=get q r s 29 (start k) := by
  obtain ⟨a,b,c,d⟩ := operands q r s k
  have f : get q r s 31 (start k+6)=(!farBit q r) := by
    unfold get at *
    rw [show start k+6=start k+5+1 by omega,Carrier.advance,
      show (↑(31:Nat):Int)-2=↑(29:Nat) by decide,
      show (↑(31:Nat):Int)-1=↑(30:Nat) by decide,a,b,localRule,Bool.true_or,Bool.xor_true]
  have g : get q r s 32 (depart k)=(farBit q r && r) := by
    unfold get at *
    rw [depart,show start k+7=start k+6+1 by omega,Carrier.advance,
      show (↑(32:Nat):Int)-2=↑(30:Nat) by decide,
      show (↑(32:Nat):Int)-1=↑(31:Nat) by decide,c,f,d]
    cases q <;> cases r <;> decide
  refine ⟨f,g,?_⟩
  rw [g,(splitPair q r s k).2.2.1]
  cases q <;> cases r <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
