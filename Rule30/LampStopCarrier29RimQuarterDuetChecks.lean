import Rule30.LampStopCarrier29RimQuarterDuetScript

/-! Three arithmetic branches, and a second breakdown of the longer positive branch at seven different cuts. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

/-- Common checkpoints at marker ages 0, 3, 7, 11, 26 and 44. -/
def script (b e : Bool) : List Op :=
  let first : Op := ⟨3,false,2,1,true⟩
  if e then
    [first,⟨4,false,2,2,true⟩,⟨4,true,2,2,true⟩,⟨15,true,2,3,true⟩,⟨18,false,1,0,true⟩]
  else if b then
    [first,⟨4,true,3,2,false⟩,⟨4,false,3,0,true⟩,⟨15,false,0,3,true⟩,⟨18,false,1,2,false⟩]
  else
    [first,⟨4,true,3,2,false⟩,⟨4,true,3,2,false⟩,⟨15,false,1,3,false⟩,⟨18,false,1,0,false⟩]

/-- In the positive branch the 12→21 operation adds the incoming flag,
21→24 adds one plus the new flag, 24→34 decrements, and the last
two operations each add twice the current flag. -/
def detail : List Op :=
  [⟨8,true,2,0,true⟩,⟨4,true,3,2,false⟩,⟨9,false,0,1,true⟩,⟨3,false,1,1,false⟩,
   ⟨10,false,3,0,false⟩,⟨6,false,0,2,true⟩,⟨4,false,0,2,false⟩]

theorem checked (b e : Bool) : valid b e 0 (script b e)=true := by
  cases b <;> cases e <;> decide +kernel

theorem detailed (b : Bool) : valid b true 0 detail=true := by
  cases b <;> decide +kernel

/-- The result at age 44 in the three branches, in terms of the state
at arrival. -/
def result (b e : Bool) (s : State) :=
  if e then s.step false 2 2 true
  else if b then s.step true 1 2 true
  else s.step false 3 2 true

theorem effect (b e : Bool) (s : State) :
    execute s (script b e)=result b e s := by
  have h : ∀b e a : Bool, ∀p : Fin 4,
      execute ⟨a,p⟩ (script b e)=result b e ⟨a,p⟩ := by decide +kernel
  exact h b e s.high s.pair

theorem Ready.finish {x : Row} {n : Nat} {b e : Bool} {s : State}
    (h : Ready x n b e 0 s) : read (frame x 44) n=result b e s := by
  have f := (h.play (checked b e)).bits
  rwa [effect,show ticks 0 (script b e)=44 by cases b <;> cases e <;> decide] at f

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
