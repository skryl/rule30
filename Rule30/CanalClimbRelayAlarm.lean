import Rule30.CanalClimbRelayRun

namespace Rule30.CanalClimb.Relay
open ForwardLoom.Braid ForwardLoom.Braid.Relay
open Rule30.Plan.Packed (pack pack_lt pack_bit join)
open Packet (Has evolve)

open Coupler.Climb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open QueueVeto.Contact
variable (p : Program) (m : Nat) (c d b : Bool) (e : Row)

/-- The observer can watch a single stationary cell at every tick,
beginning at tick zero. Both tests recognize exactly the last output. -/
theorem detector :
    ((∃ t, three (board p m c d b e) 0 t) ↔ p.memory d b (rounds m+1)=c) ∧
    ((∃ t, two (board p m c d b e) 0 t) ↔ p.memory d b (rounds m+1)=c) := by
  have r := (ready p m c d b e).detector
  rwa [output] at r

theorem first (h : p.memory d b (rounds m+1)=c) :
    Onset (three (board p m c d b e) 0) (403*cycles m+311) ∧
    Onset (two (board p m c d b e) 0) (403*cycles m+324) :=
  (ready p m c d b e).alarm ((output p m c d b e).trans h)

theorem never (h : p.memory d b (rounds m+1)≠c) (t : Nat) :
    ¬three (board p m c d b e) 0 t ∧ ¬two (board p m c d b e) 0 t :=
  ⟨fun a => h ((detector p m c d b e).1.mp ⟨t,a⟩),
   fun a => h ((detector p m c d b e).2.mp ⟨t,a⟩)⟩

/-- A separate diagnostic copy of the final row with one forced output.
No edit is used in the board or either detector. -/
def probe (v : Bool) :=
  ForwardLoom.Braid.edit (run (board p m c d b e) (16*cycles m)) (port m) v

theorem causal (v : Bool) : (∃ t,hit (run (probe p m c d b e v) t) 0) ↔ v=c := by
  have h := ready p m c d b e
  have r : Ready (probe p m c d b e v) (edge 0 (cycles m)) c := by
    constructor
    · intro i
      rw [probe,ForwardLoom.Braid.edit,if_neg (by unfold port;omega)]
      exact h.1 i
    intro i u
    rw [probe,ForwardLoom.Braid.edit,if_neg (by unfold port;omega)]
    exact h.2 i u
  have s : probe p m c d b e v (edge 0 (cycles m)+124)=v := by
    rw [probe,ForwardLoom.Braid.edit,port,if_pos rfl]
  have g : edge 0 (cycles m)-41*↑(3*cycles m:Nat)=0 := by unfold edge;omega
  constructor
  · rintro ⟨t,f⟩
    apply Classical.byContradiction
    intro l
    have q := (r.lock (fun w => l (s.symm.trans w))).1 (3*cycles m) t
    rw [g] at q
    exact q f
  intro l
  obtain ⟨a,u⟩ := r.send (s.trans l)
  have w := (deliver a u (3*cycles m)).1.1
  rw [g] at w
  exact ⟨_,w⟩

end Rule30.CanalClimb.Relay
