import Rule30.TideCheckpoint
import Rule30.TideTrio

/-! Twenty-four independent numerical trajectories, checked in the
kernel. The source with no generated signal is handled by Retry. -/
namespace Rule30.TideKernel.Trio
open Lean Meta Elab Checkpoint
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 800000000

private def trials : List (Name × Bool × Bool × Bool) :=
  [(`none,false,false,false),(`last,false,false,true),
   (`middle,false,true,false),(`tail,false,true,true),
   (`first,true,false,false),(`ends,true,false,true),
   (`front,true,true,false),(`all,true,true,true)]

private def certify (tag : Name) (z u a t : Nat) (expected : Bool) : TermElabM Unit := do
  let (p,h) ← orbit (tag ++ `head) z (u/11)
  for (label,f,g,b) in trials do
    let branch := tag ++ label
    let answer := if f || g || b then expected else !expected
    let q := restart p u a f g b
    let mid := mkAppN (mkConst ``restart) #[num p,num u,num a,bool f,bool g,bool b]
    let r ← proved (branch ++ `resume) mid (num q) (← mkEqRefl (num q))
    let (v,j) ← orbit branch q (Cursor.rounds t (u+short+long))
    let e ← proved (branch ++ `endBit) (mkApp (mkConst ``score) (num v))
      (bool answer) (← mkEqRefl (bool answer))
    let goal := mkAppN (mkConst ``result) #[num z,num u,num a,num t,bool f,bool g,bool b]
    let pf := mkAppN (mkConst ``finish)
      #[num z,num u,num a,num t,num p,num q,num v,bool f,bool g,bool b,bool answer,h,r,j,e]
    discard <| proved branch goal (bool answer) pf

run_elab certify `Rule30.Penta.Equal.Trio.right 758495957852 3800 3817 165904 false
run_elab certify `Rule30.Penta.Equal.Trio.left 755919205952 2776 2793 165904 false
run_elab certify `Rule30.Penta.Equal.Trio.pair 755914244096 27352 27369 165904 true

end Rule30.TideKernel.Trio
