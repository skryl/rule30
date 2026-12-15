import Rule30.WatchHeadCanalLaneResult
import Lean.Elab.Command

/-! Checkpointed verification of long finite cones. The elaborator
only proposes packed intermediate numerals. Each transition is
proved separately by reducing the parallel Rule 30 equation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
open Packet
open Watched.Control.Motion.Vault (Ray.walk Ray.hop Ray.hop_bit)

def Across (a t w z : Nat) : Prop :=
  ∀ {x : Row} {j : Int}, Has x j (w+2*t) a → Has (run x t) (j+↑t) w z

variable {a b z u v w : Nat}

private theorem advance {x : Row} {j : Int} (h : Has x j (w+2*u) a) :
    Has (run x u) (j+↑u) w (Ray.walk a u) := by
  induction u generalizing w with
  | zero => simpa only [run,Int.natCast_zero,Int.add_zero,Ray.walk] using h
  | succ u ih =>
    have p := ih (w:=w+2) (by rw [show w+2+2*u=w+2*(u+1) by omega];exact h)
    intro i l
    rw [Ray.walk,Ray.hop_bit,p _ (by omega),p _ (by omega),p _ (by omega),run,Rule30.step]
    congr 2 <;> omega

theorem checked (e : Ray.walk a u % 2^w=z) : Across a u w z := by
  intro x j h i l
  rw [←e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact advance h i l

theorem Across.join (p : Across a u (w+2*v) b) (q : Across b v w z) :
    Across a (u+v) w z := by
  intro x j h
  rw [run_add,show j+↑(u+v:Nat)=j+↑u+↑v by omega]
  exact q (p (by rw [show w+2*v+2*u=w+2*(u+v) by omega];exact h))

open Lean Elab Command

elab "laneCheckpoint% " src:ident n:num w:num edit:num : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo src)
  let some (.lit (.natVal a)) := c.value? | throwError "expected an initial numeral"
  let mut z := a
  if edit.getNat != 0 then
    z := z ^^^ (1 <<< edit.getNat)
  for _ in [:n.getNat] do
    z := Ray.hop z
  return mkRawNatLit (z &&& ((1 <<< w.getNat)-1))

private def lit (n : Nat) := Syntax.mkNumLit (toString n)

elab "laneCone " out:ident src:ident t:num w:num chunk:num : command => do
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
    let width := w.getNat+2*(n-last)
    let d := last - offset k
    let date := lit d
    let m := lit width
    let v := point (k+1)
    let u := point k
    let proof := label (k+1)
    let stepName := mkIdent (out.getId.appendAfter s!"_single{k}")
    if k+1 == chunks then
      elabCommand (← `(def $v : Nat := laneCheckpoint% $u $date $m 0))
    else
      elabCommand (← `(private def $v : Nat := laneCheckpoint% $u $date $m 0))
    elabCommand (← `(private theorem $stepName : Across $u $date $m $v :=
      checked (by decide +kernel)))
    if k == 0 then
      elabCommand (← `(private theorem $proof : Across $src $date $m $v := $stepName))
    else
      let prev := label k
      elabCommand (← `(private theorem $proof : Across $src $(lit last) $m $v :=
        Across.join (u:=$(lit (offset k))) (v:=$date) $prev $stepName))
  let finalName := mkIdent (out.getId.appendAfter "_certified")
  let finalStep := label chunks
  elabCommand (← `(theorem $finalName : Across $src $t $w $out := $finalStep))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
