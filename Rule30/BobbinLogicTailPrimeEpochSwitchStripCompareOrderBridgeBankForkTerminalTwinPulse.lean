import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRoute

/-! Four blank-ended test rows suffice for the long part of the
verification. The two additional data pins will be introduced
by proving agreement on the entire lower prefix. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1000000000

def nor (a b : Bool) := !(a || b)

def code (a b c d : Bool) := word low 0 58288 ^^^
  ((a.toNat <<< 53204) ||| (b.toNat <<< 53203) |||
    ((!c).toNat <<< 58285) ||| ((!d).toNat <<< 58284))

def input (a b c d : Bool) := tape (code a b c d)

def pulse (a b : Bool) :=
  let x := code a b true true
  (((evolve x 2541).testBit 58285) == b) &&
  (((evolve x 2541).testBit 58286) == a) &&
  (((evolve x 2543).testBit 58286) == (a ^^ b)) &&
  !(evolve x 2544).testBit 58287 &&
  (word x 7056 58288 == word low 0 58288)

theorem idle : pulse false false=true := by decide +kernel

theorem west : pulse false true=true := by decide +kernel

theorem east : pulse true false=true := by decide +kernel

theorem both : pulse true true=true := by decide +kernel

theorem checks (a b : Bool) : pulse a b=true := by
  cases a <;> cases b
  · exact idle
  · exact west
  · exact east
  exact both

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
