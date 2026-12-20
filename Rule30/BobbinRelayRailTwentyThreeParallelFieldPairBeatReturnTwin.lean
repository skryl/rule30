import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturnPins

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Align the new register with the earlier 96-tick clock. After two extra visits the new marker is available to arbitrary further operations. If the old counter still has enough pulses, both complete registers coexist in the same row.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

namespace Return
open Link

variable {x s : Tape} {n i j k : Nat} {a b c z : Bool}

def extra (s : Tape) := prefixTape (copies Select.finish 2) (reserve 6 s)

theorem delay (hn : 2≤n) (h : Running x n 0 z) (d : drop x n=extra s) :
    Running (steps x 72) (n+112) 0 z ∧ drop (steps x 72) (n+112)=s := by
  have f := elapsed (repeated (Machine.Finite.idle z) 2) hn h d
  rw [cost,show width Select.finish=56 by rfl,show 0+3*2=6+0 from rfl] at f
  have r : trace (steps x 72) (n+112) 72=stack 6 := f.pulses
  have t : drop x (n+width (copies Select.finish 2))=reserve 6 s := endStock d
  rw [cost,show width Select.finish=56 by rfl] at t
  rw [show 56*2=112 from rfl] at t
  exact ⟨f.delay,by rw [Repeat.before,r,t,reserve,Repeat.packed]⟩

theorem together (hn : 2≤n) (h : Running x n (8*i) false)
    (d : drop x n=load j b c (extra s)) (l : j≤i) :
    let y := steps x (96*(j+2))
    let f := active (decide (j<i)) b c
    (∀r≤i, Output (steps x (96*r+21)) (n+20) (decide (r<i)) b true c) ∧
    steps x (96*j+21) (n+23)=f ∧ Running y (n+290) 0 f ∧ drop y (n+290)=s ∧
    (j+2≤i → State y n (i-(j+2)) b true c) := by
  obtain ⟨q,m,e⟩ := run hn h d l
  have f := status h d
  have v := delay (by omega) m e
  rw [←steps_add,show 96*j+120+72=96*(j+2) by omega] at v
  exact ⟨fun _ w => (f.gate hn w).2,q,v.1,v.2,fun e => f.visit e⟩

theorem assigned (hn : 2≤n) (h : Running x n (8*i) false)
    (d : drop x n=load j b c (extra s)) (l : j≤i) (z : Bool) :
    let y := steps (RingScan.replace (steps x (96*j+21)) (n+23) z) 171
    Running y (n+290) 0 z ∧ drop y (n+290)=s := by
  obtain ⟨m,e⟩ := trial hn h d l z
  have f := delay (by omega) m e
  rw [←steps_add] at f
  exact f

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
