import Rule30.CouplerStripeBankForkOrbit

/-! Two kernel-checked orbits for the fixed-high program. -/
namespace Rule30.WriteChain.Bank.ForkCheck
open Lean Meta Elab
open TideKernel.Checkpoint (num bool proved)
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1600000000

private def certify : TermElabM Unit := do
  let tag := `Rule30.WriteChain.Bank.ForkCheck
  let (x,a) ← generate (tag ++ `zero) (start false)
  let (y,b) ← generate (tag ++ `one) (start true)
  let goal := mkApp2 (mkConst ``check) (num x) (num y)
  let e ← proved (tag ++ `finalCells) goal (bool true) (← mkEqRefl (bool true))
  let pf := mkAppN (mkConst ``finish) #[num x,num y,a,b,e]
  discard <| proved (tag ++ `both) (mkConst ``computed) (bool true) pf

run_elab certify

theorem verified : computed=true := both

end Rule30.WriteChain.Bank.ForkCheck
