import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanPacked

/-! Exact dates for the selected physical control. A kernel
certificate checks the initial return and the four input pairs
on one reference row. The other phases use the proved returns. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
open Phase.Arc (delay)

def pass (x : Nat) (r s : Bool) :=
  let k := 21+delay 4 r s
  (((frame x k).testBit 87865) == (!(r && !s))) &&
  !(frame x k).testBit 87866 && high x k && !high x (k+16)

def check (x : Nat) := verified x && pass x false false && pass x true false &&
  pass x false true && pass x true true

def computed := check checkpoint

theorem close (v : Nat) (h : frame 0x2473 176768=v) (e : check v=true) :
    computed=true := by rw [computed,checkpoint,h,e]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
