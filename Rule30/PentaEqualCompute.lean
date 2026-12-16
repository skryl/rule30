import Rule30.TideCheckpoint
import Rule30.TideCursor

/-! One ordinary computation for each of four canonical inputs.
Only the three inputs with a generated head have an edited trial. -/
namespace Rule30.TideKernel.Cursor
open Lean Meta Elab Checkpoint
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

def certify (tag : Name) (z u a t : Nat) (expected active : Bool) : TermElabM Unit := do
  let (p,h) ← orbit (tag ++ `head) z (u/11)
  for flip in (if active then [false,true] else [false]) do
    let branch := tag ++ (if flip then `flipped else `original)
    let answer := if flip then !expected else expected
    let q := restart p u a flip
    let mid := mkAppN (mkConst ``restart) #[num p,num u,num a,bool flip]
    let r ← proved (branch ++ `resume) mid (num q) (← mkEqRefl (num q))
    let (v,j) ← orbit branch q (rounds t u)
    let e ← proved (branch ++ `endBit) (mkApp (mkConst ``score) (num v))
      (bool answer) (← mkEqRefl (bool answer))
    let goal := mkAppN (mkConst ``result) #[num z,num u,num a,num t,bool flip]
    let pf := mkAppN (mkConst ``finish)
      #[num z,num u,num a,num t,num p,num q,num v,bool flip,bool answer,h,r,j,e]
    discard <| proved branch goal (bool answer) pf

run_elab certify `Rule30.Penta.Equal.zero 758490019760 216 244 145708 true false
run_elab certify `Rule30.Penta.Equal.right 758495957852 3800 3817 145708 false true
run_elab certify `Rule30.Penta.Equal.left 755919205952 2776 2793 145708 false true
run_elab certify `Rule30.Penta.Equal.both 755914244096 27352 27369 145708 true true

end Rule30.TideKernel.Cursor
