import Rule30.CompassQueueFlareRetryTrace
import Lean.Elab.Command

/-! Checkpointed all-tick scans for a stationary word, including
a possible single-cell intervention. Each intermediate value is
proposed by the elaborator and verified by the kernel. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway

def stride (z t : Nat) :=
  ((z <<< 1) ||| ((0x10d3c3af24b8e514b2db6d353ac568b59ad:Nat) >>> (t%137))%2) ^^^ (z ||| (z>>>1))

def advance (d j z t : Nat) :=
  if t+1=d then stride z t ^^^ (1<<<(j+10)) else stride z t

def seen (z : Nat) := (z>>>2588)%65536==14789

def scan (d j hit : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,z,y => z==y
  | k+1,t,z,y =>
    (seen z==(t==hit)) && scan d j hit k (t+1) (advance d j z t) y

theorem join {d j hit z x y n m t : Nat}
    (f : scan d j hit n t z x=true) (g : scan d j hit m (t+n) x y=true) :
    scan d j hit (n+m) t z y=true := by
  induction n generalizing t z with
  | zero =>
    rw [scan,beq_iff_eq] at f
    rw [Nat.zero_add,f]
    exact g
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at f
    rw [Nat.succ_add,scan,Bool.and_eq_true]
    exact ⟨f.1,ih f.2 (by rw [show t+1+n=t+(n+1) by omega];exact g)⟩

def beginning (z : Nat) := 0x2aa71fca8c2 ||| z<<<52

def Good (d j hit z : Nat) := ∃ y, scan d j hit 28644 0 (beginning z) y=true

open Lean Elab Command

elab "runwaySeed% " src:num : term => return mkRawNatLit (beginning src.getNat)

elab "runwayPoint% " src:ident d:num j:num t:num n:num : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo src)
  let some (.lit (.natVal a)) := c.value? | throwError "expected an initial numeral"
  let mut z := a
  for i in [:n.getNat] do
    z := advance d.getNat j.getNat z (t.getNat+i)
  return mkRawNatLit z

private def lit (n : Nat) := Syntax.mkNumLit (toString n)

elab "runwayTrace " out:ident src:num d:num j:num hit:num block:num : command => do
  let range := 28644
  let size := block.getNat
  if size == 0 then throwError "expected a positive block length"
  let chunks := (range+size-1)/size
  let offset (k : Nat) := min (size*k) range
  let label (k : Nat) := mkIdent (out.getId.appendAfter s!"_step{k}")
  let point (k : Nat) := mkIdent (out.getId.appendAfter s!"_at{k}")
  elabCommand (← `(private def $(point 0) : Nat := runwaySeed% $src))
  for k in [:chunks] do
    let t := lit (offset k)
    let n := lit (offset (k+1) - offset k)
    let old := point k
    let next := point (k+1)
    let part := mkIdent (out.getId.appendAfter s!"_part{k}")
    let proof := label (k+1)
    elabCommand (← `(private def $next : Nat := runwayPoint% $old $d $j $t $n))
    elabCommand (← `(private theorem $part : scan $d $j $hit $n $t $old $next=true :=
      by decide +kernel))
    if k == 0 then
      elabCommand (← `(private theorem $proof :
        scan $d $j $hit $n 0 (beginning $src) $next=true := $part))
    else
      let prev := label k
      elabCommand (← `(private theorem $proof :
        scan $d $j $hit $(lit (offset (k+1))) 0 (beginning $src) $next=true :=
        join (n:=$t) (m:=$n) $prev $part))
  elabCommand (← `(theorem $out : Good $d $j $hit $src :=
    ⟨$(point chunks),$(label chunks)⟩))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
