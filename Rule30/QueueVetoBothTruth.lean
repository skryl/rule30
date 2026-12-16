import Rule30.QueueVetoBothPacked
import Rule30.TideCheckpoint

/-! Both moving reads and all sixteen end verdicts. The packed
checkpoint helper proves every short segment by kernel reduction
and composes them with TideKernel.join. -/
namespace Rule30.QueueVeto.Both
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane Drives)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 12000
set_option maxHeartbeats 10000000

def expected (a b i j : Bool) := answer (a ^^ i) (b ^^ j)

theorem separate : ∀a b i,(Packed.readB a b i).testBit (B-6)=b := by decide +kernel

namespace Packed
open Lean Meta Elab TideKernel TideKernel.Checkpoint

def second (a b i j : Bool) := change (previous a b i) 763 B j 7
def endAt (v : Nat) := (few v 0 8).testBit 0

theorem completed (a b i j : Bool) (u v : Nat) (q : Bool)
    (h : second a b i j=u) (g : blocks u 841=v) (l : endAt v=q) :
    output a b i j=q := by
  change endAt (blocks (second a b i j) 841)=q
  rw [h,g,l]

private def certify (tag : Name) (a b i j : Bool) : TermElabM Unit := do
  let u := second a b i j
  let src := mkApp4 (mkConst ``second) (bool a) (bool b) (bool i) (bool j)
  let h ← proved (tag ++ `source) src (num u) (← mkEqRefl (num u))
  let (v,g) ← orbit tag u 841
  let q := expected a b i j
  let l ← proved (tag ++ `read) (mkApp (mkConst ``endAt) (num v)) (bool q)
    (← mkEqRefl (bool q))
  let goal := mkApp4 (mkConst ``output) (bool a) (bool b) (bool i) (bool j)
  let pf := mkAppN (mkConst ``completed) #[bool a,bool b,bool i,bool j,num u,num v,bool q,h,g,l]
  discard <| proved tag goal (bool q) pf

run_elab certify `Rule30.QueueVeto.Both.Packed.branch0000 false false false false
run_elab certify `Rule30.QueueVeto.Both.Packed.branch0001 false false false true
run_elab certify `Rule30.QueueVeto.Both.Packed.branch0010 false false true false
run_elab certify `Rule30.QueueVeto.Both.Packed.branch0011 false false true true
run_elab certify `Rule30.QueueVeto.Both.Packed.branch0100 false true false false
run_elab certify `Rule30.QueueVeto.Both.Packed.branch0101 false true false true
run_elab certify `Rule30.QueueVeto.Both.Packed.branch0110 false true true false
run_elab certify `Rule30.QueueVeto.Both.Packed.branch0111 false true true true
run_elab certify `Rule30.QueueVeto.Both.Packed.branch1000 true false false false
run_elab certify `Rule30.QueueVeto.Both.Packed.branch1001 true false false true
run_elab certify `Rule30.QueueVeto.Both.Packed.branch1010 true false true false
run_elab certify `Rule30.QueueVeto.Both.Packed.branch1011 true false true true
run_elab certify `Rule30.QueueVeto.Both.Packed.branch1100 true true false false
run_elab certify `Rule30.QueueVeto.Both.Packed.branch1101 true true false true
run_elab certify `Rule30.QueueVeto.Both.Packed.branch1110 true true true false
run_elab certify `Rule30.QueueVeto.Both.Packed.branch1111 true true true true

end Packed

theorem truth (a b i j : Bool) : Packed.output a b i j=expected a b i j := by
  cases a <;> cases b <;> cases i <;> cases j
  · exact Packed.branch0000
  · exact Packed.branch0001
  · exact Packed.branch0010
  · exact Packed.branch0011
  · exact Packed.branch0100
  · exact Packed.branch0101
  · exact Packed.branch0110
  · exact Packed.branch0111
  · exact Packed.branch1000
  · exact Packed.branch1001
  · exact Packed.branch1010
  · exact Packed.branch1011
  · exact Packed.branch1100
  · exact Packed.branch1101
  · exact Packed.branch1110
  · exact Packed.branch1111

end Rule30.QueueVeto.Both
