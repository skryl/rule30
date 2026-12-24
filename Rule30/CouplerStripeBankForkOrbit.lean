import Rule30.CouplerStripeBankForkBits
import Rule30.TideCheckpoint

/-! The elaborator proposes intermediate integers. The kernel checks
each block equality by reflexivity and joins it to the verified prefix.
This bounds memory without introducing an evaluation axiom. -/
namespace Rule30.WriteChain.Bank.ForkCheck
open Lean Meta Elab
open TideKernel.Checkpoint (num bool proved)
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1600000000

def generate (tag : Name) (z : Nat) : TermElabM (Nat × Expr) := do
  let mut w := z
  let mut i := 0
  let mut p ← mkEqRefl (num z)
  while i<77500 do
    let n := min 320 (77500-i)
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


end Rule30.WriteChain.Bank.ForkCheck
