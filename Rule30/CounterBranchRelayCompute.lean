import Rule30.CounterBranchRelayBits
import Rule30.TideCheckpoint

/-! Eight bounded computations. Each intermediate result is checked by kernel reflexivity, then composed with the preceding equalities. -/
namespace Rule30.CounterBranch.Relay
open Lean Meta Elab
open TideKernel.Checkpoint (num bool proved)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

set_option maxRecDepth 64000
set_option maxHeartbeats 1600000000

private def generate (tag : Name) (z : Nat) : TermElabM (Nat × Expr) := do
  let mut w := z
  let mut i := 0
  let mut p ← mkEqRefl (num z)
  while i<7704 do
    let n := min 320 (7704-i)
    let j := i+n
    let v := blocks w n
    let rhs := num v
    let lhs := mkApp2 (mkConst ``blocks) (num w) (num n)
    let next ← proved (.num (tag ++ `piece) j) lhs rhs (← mkEqRefl rhs)
    let goal := mkApp2 (mkConst ``blocks) (num z) (num j)
    let chain := mkAppN (mkConst ``join)
      #[num z,num w,rhs,num i,num n,num j,p,next,← mkEqRefl (num j)]
    p ← proved (.num (tag ++ `through) j) goal rhs chain
    w := v
    i := j
  return (w,p)

private def certify (name : Name) (q r : Bool) : TermElabM Unit := do
  let (x,a) ← generate (name ++ `zero) (word q r false)
  let (y,b) ← generate (name ++ `one) (word q r true)
  let goal := mkApp4 (mkConst ``test) (bool q) (bool r) (num x) (num y)
  let e ← proved (name ++ `finalCells) goal (bool true) (← mkEqRefl (bool true))
  let pf := mkAppN (mkConst ``finish) #[bool q,bool r,num x,num y,a,b,e]
  let target := mkApp2 (mkConst ``checked) (bool q) (bool r)
  discard <| proved name target (bool true) pf

run_elab
  certify `Rule30.CounterBranch.Relay.clear false false
  certify `Rule30.CounterBranch.Relay.copy false true
  certify `Rule30.CounterBranch.Relay.invert true false
  certify `Rule30.CounterBranch.Relay.setHigh true true

theorem verified (q r : Bool) : checked q r=true := by
  cases q <;> cases r
  · exact clear
  · exact copy
  · exact invert
  exact setHigh

end Rule30.CounterBranch.Relay
