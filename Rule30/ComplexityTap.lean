import Rule30.ComplexityBoard

/-!
The twelve-cell seed starts the register in state two. At the end
of any word the third trit is hot exactly in state two. Its high bit
is one ordinary cell, at a time and site calculated from the delay.
-/
namespace Rule30.Complexity.Actions

open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.TwentyThree.ArrayBit.Parallel.Field
open Pair.Prime
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem start (w : List Gate) : Mark (seed w) 12 (pattern 2) := by
  have q : Future (2884:Nat).testBit 12 (pattern 2) := by unfold Future;decide +kernel
  refine ⟨Race.Guard.agree (by decide) q ?_⟩
  intro i h
  rw [seed,Rec.concat,if_pos h]

theorem tap {x : Tape} {n : Nat} {i : Cell} (h : Mark x (n+1) (pattern i)) :
    steps x 2 n=decide (i=2) := by
  let q (j : Cell) := if j=2 then Carry.hot else Carry.cold
  have v : ∀j : Cell,(pattern j)[2]?=some (q j) ∧ (q j).bit=decide (j=2) := by
    decide +kernel
  exact (extract h 2 (v i).1).trans (v i).2

theorem finish (w : List Gate)
    (p : Pair.Trio.Panel (pattern 2) (pattern (run w 2)) (layout w) (Actions.width w) (pulses w 2)) :
    Rule30.run (board w) (12*pulses w 2+2)
      (↑(12*pulses w 2+2:Nat) - ↑(11+Actions.width w:Nat)) = decide (run w 2 = 2) := by
  have d : drop (seed w) 12=layout w (fun _ => false) := Rec.tail _ _ _
  have h := (p.issue (by decide) (start w) d).2
  rw [show 12+Actions.width w=11+Actions.width w+1 by omega] at h
  have e := tap h
  rw [←steps_add,←run_eq] at e
  simpa only [board,atTime,Cascade.frame,Int.zero_add] using e

end Rule30.Complexity.Actions
