import Rule30.CouplerStripeBankGateOrbit
import Rule30.CouplerStripeBankGateProgram
import Rule30.CouplerStripeBankForkCompute

/-! Reuse the two fixed-high runs and check the six new runs. Extract only right hand sides of proven equalities. Each application of finishPair checks both initial rows and iteration counts again. -/
namespace Rule30.WriteChain.Bank.Gate
open Lean Meta Elab
open TideKernel.Checkpoint (bool proved)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

private def result (q r s : Bool) : TermElabM (Expr × Expr) := do
  let n := Name.num (tag q r s ++ `through) 77500
  let e ← getConstInfo n
  let some (_,_,v) := e.type.eq? | throwError "expected an equality at {n}"
  return (v,mkConst n)

private def checkPair (name : Name) (q r : Bool) : TermElabM Unit := do
  let (x,a) ← result q r false
  let (y,b) ← result q r true
  let test := mkApp4 (mkConst ``pair) (bool q) (bool r) x y
  let e ← proved (name ++ `cells) test (bool true) (← mkEqRefl (bool true))
  let pf := mkAppN (mkConst ``finishPair) #[bool q,bool r,x,y,a,b,e]
  let lhs := mkApp2 (mkConst ``computedPair) (bool q) (bool r)
  discard <| proved name lhs (bool true) pf

run_elab
  checkPair `Rule30.WriteChain.Bank.Gate.lowLow false false
  checkPair `Rule30.WriteChain.Bank.Gate.lowHigh false true
  checkPair `Rule30.WriteChain.Bank.Gate.highLow true false
  checkPair `Rule30.WriteChain.Bank.Gate.highHigh true true

theorem verified (q r : Bool) : computedPair q r=true := by
  cases q <;> cases r
  · exact lowLow
  · exact lowHigh
  · exact highLow
  exact highHigh

end Rule30.WriteChain.Bank.Gate
