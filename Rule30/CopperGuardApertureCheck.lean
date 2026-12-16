import Rule30.CopperGuardAperture
import Lean.Elab.BuiltinEvalCommand
/-! The elaborator proposes the 38 finite charts. Each complete
column update is checked by kernel reflexivity before inclusion
in the chain. No external SAT certificate is used. -/
namespace Rule30.Copper.GuardAperture
open Lean Meta Elab
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 400000000

private def checked (name : Name) (lhs rhs pf : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {
    name
    levelParams := []
    type := ← mkEq lhs rhs
    value := pf
  })
  return mkConst name

private def certify (tag : Name) : TermElabM Unit := do
  let mut c := strip 0
  let mut prev := toExpr c
  let mut proof ← checked (tag ++ `initial) (mkApp (mkConst ``strip) (mkRawNatLit 0))
    prev (← mkEqRefl prev)
  for i in [:38] do
    let k := mkRawNatLit i
    let j := mkRawNatLit (i+1)
    c := layer i c
    let rhs := toExpr c
    let eq := mkApp2 (mkConst ``layer) k prev
    let update ← checked (.num (tag ++ `pass) i) eq rhs (← mkEqRefl rhs)
    let link := mkAppN (mkConst ``join) #[k,prev,rhs,proof,update]
    proof ← checked (.num (tag ++ `through) (i+1)) (mkApp (mkConst ``strip) j) rhs link
    prev := rhs
  let n := mkRawNatLit 38
  let yes := mkConst ``Bool.true
  let e ← checked (tag ++ `void) (mkApp (mkConst ``empty) prev) yes (← mkEqRefl yes)
  let result := mkAppN (mkConst ``done) #[n,prev,proof,e]
  discard <| checked tag (mkApp (mkConst ``empty) (mkApp (mkConst ``strip) n)) yes result

run_elab certify `Rule30.Copper.GuardAperture.blocked

end Rule30.Copper.GuardAperture
