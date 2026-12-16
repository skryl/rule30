import Rule30.TideCheckpoint

/-! Independently checked packed trajectories for the two Match
sources, with and without an intervention on the singleton. -/
namespace Rule30.TideKernel
open Lean Meta Elab Checkpoint
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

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
