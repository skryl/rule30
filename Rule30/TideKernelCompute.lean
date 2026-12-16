import Rule30.TideKernel
import Lean.Elab.BuiltinEvalCommand

/-! Check long orbits in bounded-memory pieces. The metaprogram
proposes packed checkpoints. Each transition between checkpoints is
proved by ordinary kernel reflexivity, and the proof for each prefix
uses TideKernel.join. Only the final four theorems are needed below. -/
namespace Rule30.TideKernel
open Lean Meta Elab
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

private def proved (name : Name) (lhs rhs pf : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {
    name
    levelParams := []
    type := ← mkEq lhs rhs
    value := pf
  })
  return mkConst name

private def num := mkRawNatLit
private def bool (b : Bool) := mkConst (if b then ``Bool.true else ``Bool.false)

private def orbit (tag : Name) (z count : Nat) : TermElabM (Nat × Expr) := do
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

private def certify (tag : Name) (z : Nat) (expected : Bool) : TermElabM Unit := do
  let (p,h) ← orbit (tag ++ `head) z 8829
  for flip in [false,true] do
    let branch := tag ++ (if flip then `flipped else `original)
    let answer := if flip then !expected else expected
    let q := restart p flip
    let mid := mkApp2 (mkConst ``restart) (num p) (bool flip)
    let r ← proved (branch ++ `resume) mid (num q) (← mkEqRefl (num q))
    let (v,j) ← orbit branch q 36669
    let e ← proved (branch ++ `endBit) (mkApp (mkConst ``score) (num v))
      (bool answer) (← mkEqRefl (bool answer))
    let goal := mkApp2 (mkConst ``result) (num z) (bool flip)
    let pf := mkAppN (mkConst ``finish)
      #[num z,num p,num q,num v,bool flip,bool answer,h,r,j,e]
    discard <| proved branch goal (bool answer) pf

run_elab certify `Rule30.TideKernel.stop 14843510079120 true
run_elab certify `Rule30.TideKernel.loop 14843407060564 false

end Rule30.TideKernel
