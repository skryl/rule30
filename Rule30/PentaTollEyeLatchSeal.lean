import Rule30.PentaTollEyeLatchWord

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

/-- At every tick before the endpoint the two bits at the left
edge of the shrinking cone have identical values in both trials. -/
def seals : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,a,b,y,z => a==y && b==z
  | n+1,a,b,y,z =>
      ((a &&& 3) == (b &&& 3)) &&
      seals n (Plan.Packed.update 1 a) (Plan.Packed.update 1 b) y z

variable {a b c d y z n m : Nat}

theorem glue (h : seals n a b c d=true) (k : seals m c d y z=true) :
    seals (n+m) a b y z=true := by
  induction n generalizing a b with
  | zero =>
    rw [seals,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
    rw [Nat.zero_add,h.1,h.2]
    exact k
  | succ n ih =>
    rw [seals,Bool.and_eq_true] at h
    rw [Nat.succ_add,seals,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

open Lean Elab Command

elab "latchNext% " src:ident n:num : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo src)
  let some (.lit (.natVal a)) := c.value? | throwError "packed slice expected"
  let mut z := a
  for _ in [:n.getNat] do
    z := z ^^^ ((z >>> 1) ||| (z >>> 2))
  return mkRawNatLit z


private def numeral (n : Nat) := Syntax.mkNumLit (toString n)

/-- Numerals proposed here are independently recomputed by the kernel. -/
elab "latchTrace " key:ident u:ident v:ident n:num block:num : command => do
  let h := n.getNat
  let cap := block.getNat
  if h*cap=0 then throwError "positive lengths required"
  let name (s : String) (k : Nat) := mkIdent (key.getId.appendAfter s!"_{s}{k}")
  let row (a : TSyntax `ident) (s : String) (k : Nat) :=
    if k=0 then a else name s k
  let count := (h+cap-1)/cap
  for k in [:count] do
    let i := row u "a" k
    let j := row v "b" k
    let f := row u "a" (k+1)
    let g := row v "b" (k+1)
    let span := numeral (min cap (h-k*cap))
    let bound := numeral (min h ((k+1)*cap))
    let proof := name "one" k
    let total := name "all" (k+1)
    elabCommand (← `(private def $f : Nat := latchNext% $i $span))
    elabCommand (← `(private def $g : Nat := latchNext% $j $span))
    elabCommand (← `(private theorem $proof : seals $span $i $j $f $g=true :=
      by decide +kernel))
    if k=0 then
      elabCommand (← `(private theorem $total : seals $bound $u $v $f $g=true := $proof))
    else
      let old := name "all" k
      let start := numeral (k*cap)
      elabCommand (← `(private theorem $total : seals $bound $u $v $f $g=true :=
        glue (n:=$start) (m:=$span) $old $proof))
  let last := name "all" count
  elabCommand (← `(theorem $key : ∃a b, seals $n $u $v a b=true := ⟨_,_,$last⟩))

end Rule30.Penta.Toll.EyeLatch
