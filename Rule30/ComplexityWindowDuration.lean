import Rule30.ComplexityWindowOverlap
import Rule30.ComplexityPhase

/-!
A count-preserving trigger needs linear physical time even with an
unrestricted initializer. This uses its actions at just three counts.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x s : Tape} {w d n i j : Nat}

/-- The zero-versus-one contract precludes long overlapping pulse
trains for *any* execution with the same installed stock. -/
theorem short (sensor : Sensor s w d) (e : drop x n=s)
    (h : Distance x n i) (q : Distance (steps x d) (n+w) j) :
    12*i<d+(47*w+22) ∨ 12*j<47*w+22 := by
  by_cases a : d+(47*w+22)≤12*i
  · right
    apply Nat.lt_of_not_ge
    intro b
    have r := overlap h q a b
    rw [e] at r
    exact noFixed sensor r
  exact .inl (by omega)

theorem duration (sensor : Sensor s w d) (e : drop x n=s)
    (h : Distance x n i) (q : Distance (steps x d) (n+w) i) :
    12*i<95*d+868 := by
  have z := short sensor e h q
  have t := range sensor
  omega

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel

namespace Rule30.Complexity.Sweep.Trigger
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field
set_option Elab.async false

variable {n i : Nat}

/-- This statement does not assume a layout, input separation,
a fixed prefix or even an efficient way to print the initial row. -/
theorem ticksFor (g : Trigger n) (l : i<2*n) : 12*i<95*g.ticks+868 := by
  let s := g.pack Rail.Profile.History.clear
  have sensor : Lift.Window.Sensor s g.width g.ticks := by
    intro x j r b p h e
    exact (g.works b (by omega) h e).1
  obtain ⟨h,e⟩ := Machine.Fixed.launch i false s
  have z := (g.works (by omega) l h e).1
  exact Lift.Window.duration sensor e h.pulses z.pulses

theorem linearTime (g : Trigger n) : 24*n<95*g.ticks+880 := by
  by_cases p : n=0
  · omega
  have z := g.ticksFor (i:=2*n-1) (by omega)
  omega

end Rule30.Complexity.Sweep.Trigger
