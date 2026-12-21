import Rule30.ComplexityWindowStock
import Rule30.ComplexityPhase

/-!
Exact whole-clock placements for a fixed count-preserving trigger
last for at most 94 slots, at every positive branching-program width.
The conclusion concerns Trigger.Layout, whose alignment acts on the
trigger alone. A joint panel with an arbitrary unwind function has
different hypotheses.
-/
namespace Rule30.Complexity.Sweep
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option Elab.async false

variable {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
open Rail Profile Fifteen.Branch.Pick.Short.Growth
namespace Trigger.Layout

variable {g : Trigger n} {budget : Nat}

def age (n : Nat) (pulses : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => pulses t + 303*(2*n+2)

theorem load (j : Nat) (s : Tape) : Flow.back j s=reserve (303*j) s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Flow.back,ih,Lift.Window.pool,Nat.mul_succ,Nat.add_comm 303]

theorem clock (t : Nat) (p : Nat → Nat) (s : Tape) :
    before n p t s=reserve (age n p t) s := by
  cases t with
  | zero => rfl
  | succ t => rw [before,load,Lift.Window.pool,age]

theorem initial (l : Layout g budget) (b : 0<budget) :
    Lift.Window.Installed g.pack g.width (l.pulses 0) := by
  have a (s : Tape) : g.pack s = l.tile 0 (reserve (l.pulses 0) s) := l.align 0 b s
  constructor
  · intro s t i h
    rw [a s,a t]
    exact (l.fixed 0 b).same _ _ i h
  · intro s
    rw [a s,(l.fixed 0 b).endAt]

theorem scheduled (l : Layout g budget) (t : Nat) (b : t<budget) :
    Lift.Window.Placed g.pack g.width (age n l.pulses t) (l.pulses t) := by
  intro s
  rw [←clock,l.align t b,(l.fixed t b).endAt]

theorem rate (l : Layout g budget) (pos : 0<n) (t : Nat) (b : t≤budget) :
    12*age n l.pulses t=t*g.later := by
  induction t with
  | zero => simp [age]
  | succ t ih =>
    have p := Lift.Window.periods (l.initial (by omega)) (l.scheduled t (by omega))
    have z := l.duration pos (by omega)
    rw [age,p,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc 12 303,←z,ih (by omega),
      Nat.succ_mul t g.later,later]
    omega

theorem budgetBound (l : Layout g budget) (pos : 0<n) : budget≤94 := by
  apply Nat.le_of_not_gt
  intro large
  have sense : Lift.Window.Sensor (g.pack History.clear) g.width g.ticks := by
    intro x j i h e u f
    exact (g.works h (by omega) u f).1
  have h := Lift.Window.latest (l.initial (by omega)) (l.scheduled 94 large) sense
  rw [l.rate pos 94 (by omega),later] at h
  omega

end Trigger.Layout
end Rule30.Complexity.Sweep
