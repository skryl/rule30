import Rule30.TideKernel
import Lean.Elab.BuiltinEvalCommand

/-! Check long orbits in bounded-memory pieces. The metaprogram
proposes packed checkpoints. Each transition between checkpoints is
proved by ordinary kernel reflexivity, and the proof for each prefix
uses TideKernel.join. The caller chooses the input and the number of cycles. -/
namespace Rule30.TideKernel.Checkpoint
open Lean Meta Elab
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

def proved (name : Name) (lhs rhs pf : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {
    name
    levelParams := []
    type := ← mkEq lhs rhs
    value := pf
  })
  return mkConst name

def num := mkRawNatLit
def bool (b : Bool) := mkConst (if b then ``Bool.true else ``Bool.false)

def orbit (tag : Name) (z count : Nat) : TermElabM (Nat × Expr) := do
  let mut w := z
  let mut i := 0
  let mut proof ← mkEqRefl (num z)
  while i<count do
    let n := min 112 (count-i)
    let j := i+n
    let v := blocks w n
    let rhs := num v
    let lhs := mkApp2 (mkConst ``blocks) (num w) (num n)
    let next ← proved (.num (tag ++ `piece) j) lhs rhs (← mkEqRefl rhs)
    let full := mkApp2 (mkConst ``blocks) (num z) (num j)
    let combined := mkAppN (mkConst ``join)
      #[num z,num w,rhs,num i,num n,num j,proof,next,← mkEqRefl (num j)]
    proof ← proved (.num (tag ++ `through) j) full rhs combined
    w := v
    i := j
  return (w,proof)

end Rule30.TideKernel.Checkpoint
