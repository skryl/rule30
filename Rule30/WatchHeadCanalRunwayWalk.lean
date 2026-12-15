import Rule30.WatchHeadCanalRunway
import Lean.Elab.Command

/-! Full eastern ray calculations. Each proposed checkpoint,
including each edited word, is proved in the kernel. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Watched.Control.Motion.Vault (Ray.walk)

theorem join {u v x y z : Nat} (p : Ray.walk x u=y) (q : Ray.walk y v=z) :
    Ray.walk x (u+v)=z := by rw [←Dock.Seed.add,p,q]

open Lean Elab Command

private def literal (n : Nat) := Syntax.mkNumLit (toString n)

elab "canalWalk " out:ident src:ident t:num chunk:num : command => do
  let n := t.getNat
  let block := chunk.getNat
  if n == 0 || block == 0 then throwError "positive extent required"
  let offset (k : Nat) := min (block*k) n
  let chunks := (n+block-1)/block
  let label (k : Nat) := mkIdent (out.getId.appendAfter s!"_step{k}")
  let point (k : Nat) := if k == 0 then src else if k == chunks then out
    else mkIdent (out.getId.appendAfter s!"_at{k}")
  for k in [:chunks] do
    let last := offset (k+1)
    let date := literal (last-offset k)
    let v := point (k+1)
    let u := point k
    let proof := label (k+1)
    let stepName := mkIdent (out.getId.appendAfter s!"_single{k}")
    elabCommand (← `(private def $v : Nat := laneCheckpoint% $u $date 66333 0))
    elabCommand (← `(private theorem $stepName : Ray.walk $u $date=$v := by decide +kernel))
    if k == 0 then
      elabCommand (← `(private theorem $proof : Ray.walk $src $date=$v := $stepName))
    else
      let prev := label k
      elabCommand (← `(private theorem $proof : Ray.walk $src $(literal last)=$v :=
        join (u:=$(literal (offset k))) (v:=$date) $prev $stepName))
  let finalName := mkIdent (out.getId.appendAfter "_certified")
  let finalStep := label chunks
  elabCommand (← `(private theorem $finalName : Ray.walk $src $t=$out := $finalStep))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
