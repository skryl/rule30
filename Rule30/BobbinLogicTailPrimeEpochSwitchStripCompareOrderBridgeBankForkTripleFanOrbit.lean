import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanCheck
import Rule30.TideCheckpoint

/-! The elaborator proposes the intermediate integers. The Lean
kernel checks every interval and composes the intervals. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
open Lean Meta Elab
open TideKernel.Checkpoint (num bool proved)
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1250000000

private def certify : TermElabM Unit := do
  let tag := `Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
  let z := 0x2473
  let mut w := z
  let mut i := 0
  let mut p ← mkEqRefl (num z)
  while i<176768 do
    let n := min 1024 (176768-i)
    let j := i+n
    let v := frame w n
    let rhs := num v
    let lhs := mkApp2 (mkConst ``frame) (num w) (num n)
    let next ← proved (.num (tag ++ `piece) j) lhs rhs (← mkEqRefl rhs)
    let goal := mkApp2 (mkConst ``frame) (num z) (num j)
    let chain := mkAppN (mkConst ``join)
      #[num z,num w,rhs,num i,num n,num j,p,next,← mkEqRefl (num j)]
    p ← proved (.num (tag ++ `through) j) goal rhs chain
    w := v
    i := j
  let goal := mkApp (mkConst ``check) (num w)
  let e ← proved (tag ++ `last) goal (bool true) (← mkEqRefl (bool true))
  let pf := mkAppN (mkConst ``close) #[num w,p,e]
  discard <| proved (tag ++ `done) (mkConst ``computed) (bool true) pf

run_elab certify

theorem confirmed : computed=true := done

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
