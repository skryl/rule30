import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleClock

/-! Both routed branches act on the independent third bit in the
same run. The third target updates its own preceding answer on
every intervening tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
open Carrier (ray)
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def packet (q r : Bool) : Nat → Bool
  | 0 => farBit q r
  | 1 => q
  | 2 => q ^^ r
  | _ => r

private theorem pulses : ∀q r s : Bool,∀v : Fin 4,
    (evolve (program q r s) (522+v.val)).testBit 398=packet q r v.val ∧
    (evolve (program q r s) (522+v.val)).testBit 399=false := by decide +kernel

private theorem original : ∀q r s : Bool,
    (evolve (program q r s) 522).testBit 400=s ∧
    (evolve (program q r s) 530).testBit 400=(!s) := by decide +kernel

theorem target (q r s : Bool) (k : Nat) :
    get q r s 400 (visit k)=s ∧ get q r s 400 (visit k+8)=(!s) := by
  exact ⟨(read q r s k 0 _ (by decide)).trans (original q r s).1,
    (read q r s k 8 _ (by decide)).trans (original q r s).2⟩

theorem signals (q r s : Bool) (k v : Nat) (l : v<4) :
    get q r s 398 (visit k+v)=packet q r v ∧
    get q r s 399 (visit k+v)=false := by
  rw [read _ _ _ _ _ _ (by decide),read _ _ _ _ _ _ (by decide)]
  exact pulses q r s ⟨v,l⟩

theorem update (q r s : Bool) (k v : Nat) (l : v<4) :
    get q r s 400 (visit k+v+1)=(get q r s 400 (visit k+v) ^^ packet q r v) := by
  obtain ⟨a,b⟩ := signals q r s k v l
  unfold get at *
  rw [Carrier.advance,show (↑(400:Nat):Int)-2=↑(398:Nat) by decide,
    show (↑(400:Nat):Int)-1=↑(399:Nat) by decide,a,b,localRule,Bool.false_or,Bool.xor_comm]

theorem results (q r s : Bool) (k : Nat) :
    get q r s 400 (visit k+1)=(s ^^ farBit q r) ∧
    get q r s 400 (visit k+2)=(s ^^ farBit q r ^^ q) ∧
    get q r s 400 (visit k+3)=(s ^^ nearBit q r) ∧
    get q r s 400 (visit k+4)=(s ^^ farBit q r) := by
  have f := update q r s k 0 (by decide)
  have g := update q r s k 1 (by decide)
  have h := update q r s k 2 (by decide)
  have e := update q r s k 3 (by decide)
  simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at f g h e
  rw [e,h,g,f,(target q r s k).1]
  cases q <;> cases r <;> cases s <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
