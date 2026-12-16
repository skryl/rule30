import Rule30.TideCheckpoint
import Rule30.TideEcho

/-! Thirteen kernel calculations. The first input has no generated
signal. Every other input gets all four release/echo combinations. -/
namespace Rule30.TideKernel.Echo
open Lean Meta Elab Checkpoint
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

private def trials : List (Name × Bool × Bool) :=
  [(`both,true,true),(`first,true,false),(`second,false,true),(`neither,false,false)]

private def certify (tag : Name) (z u a t : Nat) (expected active : Bool) : TermElabM Unit := do
  let (p,h) ← orbit (tag ++ `head) z (u/11)
  for (label,wake,ray) in (if active then trials else trials.take 1) do
    let branch := tag ++ label
    let answer := if wake || ray then expected else !expected
    let q := restart p u a wake ray
    let mid := mkAppN (mkConst ``restart) #[num p,num u,num a,bool wake,bool ray]
    let r ← proved (branch ++ `resume) mid (num q) (← mkEqRefl (num q))
    let (v,j) ← orbit branch q (Cursor.rounds t (u+period))
    let e ← proved (branch ++ `endBit) (mkApp (mkConst ``score) (num v))
      (bool answer) (← mkEqRefl (bool answer))
    let goal := mkAppN (mkConst ``result) #[num z,num u,num a,num t,bool wake,bool ray]
    let pf := mkAppN (mkConst ``finish)
      #[num z,num u,num a,num t,num p,num q,num v,bool wake,bool ray,bool answer,h,r,j,e]
    discard <| proved branch goal (bool answer) pf

run_elab certify `Rule30.Penta.Equal.Retry.empty 758490019760 2776 2793 165904 true false
run_elab certify `Rule30.Penta.Equal.Retry.right 758495957852 3800 3817 165904 false true
run_elab certify `Rule30.Penta.Equal.Retry.left 755919205952 2776 2793 165904 false true
run_elab certify `Rule30.Penta.Equal.Retry.pair 755914244096 27352 27369 165904 true true

end Rule30.TideKernel.Echo
