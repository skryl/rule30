import Rule30.PairGate
import Lean.Elab.Command

/-!
Build the lists of trial words used in a moving-cut certificate.
This is a source-size optimization. Each emitted proof still uses
`Pair.verified` with a kernel reduction of the entire trial list.
-/
namespace Rule30.Rotor.Front.Pair.Dispatch.Build

open Lean Elab Command

private def pack (n : Nat) (xs : Array Nat) : Nat := Id.run do
  let mut w := 0
  for x in xs.reverse do
    w := (w <<< n) ||| x
  return w

private def advance (s : Family) (k w bound cap : Nat) (dst? : Option Family) (record := true) : Trial := Id.run do
  let mut extra := 0
  for _ in [:cap] do
    if s.count <<< extra ≥ bound || s.width + extra ≥ cap then break
    extra := extra + 1
  let width := s.width + extra
  let pins := (w >>> (k-2)) &&& 3
  let mut out := #[]
  let mut delta := 0
  for i in [:s.count <<< extra] do
    let bit := E (pins ||| (s.extend i <<< 2)) &&& mask width
    out := out.push bit
    delta := delta ||| (bit ^^^ out[0]!)
  let mut gain := 0
  for _ in [:width] do
    if delta.testBit gain then break
    gain := gain + 1
  let fixed := out[0]! &&& mask gain
  let dst := match dst? with
    | some t => t
    | none =>
      let values := (out.map (· >>> gain)).qsort (· < ·)
      let uniq := values.foldl (fun (xs : Array Nat) v =>
        if xs.back? == some v then xs else xs.push v) #[]
      ⟨width-gain, uniq.size, pack (width-gain) uniq⟩
  if !record then return ⟨extra,gain,pins,fixed,0,dst⟩
  let mut map : Std.HashMap Nat Nat := {}
  for i in [:dst.count] do
    map := map.insert (dst.word i) i
  let routes := out.map fun v => map.getD ((v >>> gain) &&& mask dst.width) 1023
  return ⟨extra, gain, pins, fixed, pack 10 routes, dst⟩

private def lit (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

private def groupCode (s : Family) : CommandElabM Term := do
  `(⟨$(lit s.width), $(lit s.count), $(lit s.data)⟩)


private def trialExpr (t : Trial) : Expr :=
  let g := t.dst
  let d := mkApp3 (mkConst ``Family.mk) (mkNatLit g.width) (mkNatLit g.count) (mkNatLit g.data)
  mkApp6 (mkConst ``Trial.mk) (mkNatLit t.extra) (mkNatLit t.gain)
    (mkNatLit t.pins) (mkNatLit t.fixed) (mkNatLit t.map) d

/-- Build an ordinary list expression from the starting boundary and search hints. -/
elab "assembleDispatchBlock " w0:num srcW:num srcN:num srcD:num k0:num
    steps:num first:num join:num dstW:num dstN:num dstD:num cap:num limits:num : term => do
  let projection : Family := ⟨dstW.getNat,dstN.getNat,dstD.getNat⟩
  let mut before : Family := ⟨srcW.getNat,srcN.getNat,srcD.getNat⟩
  let mut cut := k0.getNat
  let mut raw := w0.getNat
  let mut trials := #[]
  for j in [:steps.getNat] do
    let i := first.getNat+j
    let bound := if i < join.getNat then
      (limits.getNat >>> (10*(i/45))) &&& 1023 else 100
    let use := if i+1 == join.getNat then some projection else none
    let lim := if i < join.getNat then cap.getNat else 24
    let t := advance before cut raw bound lim use
    before := t.dst
    cut := cut-2+t.gain
    raw := E raw
    trials := trials.push (trialExpr t)
  Meta.mkListLit (mkConst ``Trial) trials.toList

/-- The optional projection replaces the computed set by a checked superset. -/
elab "dispatchCutCertificate " nm:ident w0:num v0:num srcW:num srcN:num srcD:num k0:num
    steps:num block:num join:num dstW:num dstN:num dstD:num cap:num limits:num : command => do
  let s : Family := ⟨srcW.getNat,srcN.getNat,srcD.getNat⟩
  let projection : Family := ⟨dstW.getNat,dstN.getNat,dstD.getNat⟩
  let n := steps.getNat
  let step := block.getNat
  if step == 0 || n == 0 then throwError "Empty trial block"
  let w := w0.getNat
  let v := v0.getNat
  let mut before := s
  let mut cut := k0.getNat
  let mut raw := w
  let mut boundaries := #[s]
  let mut places := #[cut]
  let mut words := #[w]
  for i in [:n] do
    let bound := if i < join.getNat then
      (limits.getNat >>> (10*(i/45))) &&& 1023 else 100
    let use := if i+1 == join.getNat then some projection else none
    let lim := if i < join.getNat then cap.getNat else 24
    let t := advance before cut raw bound lim use false
    before := t.dst
    cut := cut-2+t.gain
    raw := E raw
    if (i+1)%step == 0 || i+1 == n then
      words := words.push raw
      boundaries := boundaries.push before
      places := places.push cut
  let word := mkIdent (nm.getId.appendAfter "_word")
  let drive := mkIdent (nm.getId.appendAfter "_drive")
  elabCommand (← `(private def $word : Nat := $(lit w)))
  elabCommand (← `(private def $drive : Nat := $(lit v)))
  let q (i : Nat) := mkIdent (nm.getId.appendAfter s!"_q{i}")
  for i in [:boundaries.size] do
    let g ← groupCode (boundaries[i]?.getD s)
    elabCommand (← `(private def $(q i) : Family := $g))
  let pos := fun i => lit (places[i]?.getD 0)
  let nodes := boundaries.size-1
  let mut proofs := #[]
  for i in [:nodes] do
    let a := step*i
    let b := min n (a+step)
    let pre := boundaries[i]?.getD s
    let seed := lit (words[i]?.getD 0)
    let label := mkIdent (nm.getId.appendAfter s!"_go{i}")
    let ts := mkIdent (nm.getId.appendAfter s!"_trial{i}")
    elabCommand (← `(private noncomputable def $ts : List Trial :=
      assembleDispatchBlock $seed $(lit pre.width) $(lit pre.count) $(lit pre.data) $(pos i)
        $(lit (b-a)) $(lit a) $join $dstW $dstN $dstD $cap $limits))
    elabCommand (← `(private theorem $label :
      Route $(q i) $(q (i+1)) $(pos i) $(pos (i+1))
       (evolve $word $(lit a)) ($drive >>> $(lit (2*a))) $(lit (b-a)) :=
        verified $ts (by decide +kernel)))
    proofs := proofs.push label
  let mut round := 0
  for _ in [:nodes] do
    if proofs.size ≤ 1 then break
    let mut joined := #[]
    for j in [0:proofs.size:2] do
      if j+1 == proofs.size then
        joined := joined.push proofs[j]!
      else
        let i := j * 2^round
        let k := i + 2^round
        let l := min nodes (k + 2^round)
        let a := step*i
        let b := step*k
        let c := min n (step*l)
        let label := mkIdent (nm.getId.appendAfter s!"_from{i}to{l}")
        elabCommand (← `(private theorem $label :
          Route $(q i) $(q l) $(pos i) $(pos l)
           (evolve $word $(lit a)) ($drive >>> $(lit (2*a))) $(lit (c-a)) :=
          @Route.combine $(q i) $(q k) $(q l) $word $drive
            $(pos i) $(pos k) $(pos l) $(lit (b-a)) $(lit (c-b)) $(lit a)
            $(proofs[j]!) $(proofs[j+1]!)))
        joined := joined.push label
    proofs := joined
    round := round+1
  elabCommand (← `(theorem $nm :
    Route $(q 0) $(q nodes) $(pos 0) $(pos nodes) $word $drive $(lit n) := by
    simpa only [evolve,Nat.shiftRight_zero] using $(proofs[0]!)))

end Rule30.Rotor.Front.Pair.Dispatch.Build
