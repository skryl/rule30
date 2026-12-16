import Rule30.QueueVetoDistinctPacked
import Rule30.TideCheckpoint

/-! Each checkpoint, including all three diagnostic sites, is
verified by kernel reduction. No native-decision shortcut. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 12500
set_option maxHeartbeats 10000000

theorem handoff : ∀a b i,(Packed.readC a b i).testBit 730=(a ^^ i) := by decide +kernel
theorem separate : ∀a b i k,(Packed.readB a b i k).testBit 1944=b := by decide +kernel

namespace Packed
open Lean Meta Elab TideKernel TideKernel.Checkpoint
open Both.Packed (few)

def endAt (v : Nat) := (few v 0 8).testBit 0

theorem completed (a b i k j : Bool) (u v : Nat) (q : Bool)
    (h : final a b i k j=u) (g : blocks u 889=v) (l : endAt v=q) :
    output a b i k j=q := by
  change endAt (blocks (final a b i k j) 889)=q
  rw [h,g,l]

private def certify (tag : Name) (a b i k j : Bool) : TermElabM Unit := do
  let u := final a b i k j
  let args := #[bool a,bool b,bool i,bool k,bool j]
  let src := mkAppN (mkConst ``final) args
  let h ← proved (tag ++ `source) src (num u) (← mkEqRefl (num u))
  let (v,g) ← orbit tag u 889
  let q := expected a b i k j
  let l ← proved (tag ++ `read) (mkApp (mkConst ``endAt) (num v)) (bool q)
    (← mkEqRefl (bool q))
  let goal := mkAppN (mkConst ``output) args
  let pf := mkAppN (mkConst ``completed) (args ++ #[num u,num v,bool q,h,g,l])
  discard <| proved tag goal (bool q) pf

run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch00000 false false false false false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch00001 false false false false true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch00010 false false false true false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch00011 false false false true true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch00100 false false true false false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch00101 false false true false true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch00110 false false true true false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch00111 false false true true true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch01000 false true false false false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch01001 false true false false true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch01010 false true false true false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch01011 false true false true true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch01100 false true true false false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch01101 false true true false true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch01110 false true true true false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch01111 false true true true true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch10000 true false false false false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch10001 true false false false true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch10010 true false false true false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch10011 true false false true true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch10100 true false true false false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch10101 true false true false true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch10110 true false true true false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch10111 true false true true true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch11000 true true false false false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch11001 true true false false true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch11010 true true false true false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch11011 true true false true true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch11100 true true true false false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch11101 true true true false true
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch11110 true true true true false
run_elab certify `Rule30.QueueVeto.Distinct.Packed.branch11111 true true true true true

end Packed

theorem truth (a b i k j : Bool) : Packed.output a b i k j=expected a b i k j := by
  cases a <;> cases b <;> cases i <;> cases k <;> cases j
  · exact Packed.branch00000
  · exact Packed.branch00001
  · exact Packed.branch00010
  · exact Packed.branch00011
  · exact Packed.branch00100
  · exact Packed.branch00101
  · exact Packed.branch00110
  · exact Packed.branch00111
  · exact Packed.branch01000
  · exact Packed.branch01001
  · exact Packed.branch01010
  · exact Packed.branch01011
  · exact Packed.branch01100
  · exact Packed.branch01101
  · exact Packed.branch01110
  · exact Packed.branch01111
  · exact Packed.branch10000
  · exact Packed.branch10001
  · exact Packed.branch10010
  · exact Packed.branch10011
  · exact Packed.branch10100
  · exact Packed.branch10101
  · exact Packed.branch10110
  · exact Packed.branch10111
  · exact Packed.branch11000
  · exact Packed.branch11001
  · exact Packed.branch11010
  · exact Packed.branch11011
  · exact Packed.branch11100
  · exact Packed.branch11101
  · exact Packed.branch11110
  · exact Packed.branch11111

end Rule30.QueueVeto.Distinct
