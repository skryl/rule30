import Rule30.DoubleRelayBadgeRestart
import Rule30.DoubleRelayKillPinPort

/-! A raw occupancy pin for every command and a direct zero/two
replacement at the same date. The later single-column detector
does not inspect this pin. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Admission.Fresh.KillPin (toggle)

abbrev occupied := Admission.Fresh.KillPin.act

def tick (j : Nat) := 6566*j+659
def atStep (i : Nat) := tick (3*i)
def spliceAt (x : Row) (i t : Nat) :=
  if t<atStep i then run x t else run (toggle (run x (atStep i))) (t-atStep i)

variable {p : Mealy.Program} {s r : Nat → State} {k : Nat} {v : Bool}

theorem raw (a : Execution p s) (j : Nat) :
    let x := input p (s 0)
    run x (tick j) (-300)=decide (data p s j≠0) ∧
      run x (tick j+2) (-301)=decide (data p s j=2) := by
  cases j with
  | zero => exact Admission.Fresh.KillPin.startRaw _ _
  | succ j =>
    have h := Admission.Fresh.KillPin.raw (a.path.received j)
    rw [a.next,←run_add,←run_add,
      show Serial.writeTime j+6562=tick (j+1) by unfold tick Serial.writeTime;omega,
      show Serial.writeTime j+6564=tick (j+1)+2 by unfold tick Serial.writeTime;omega] at h
    exact h

theorem accept (a : Execution p s) (j : Nat) (l : data p s j=occupied v) :
    let x := run (input p (s 0)) (tick j)
    x (-303)=v ∧ run (toggle x) 2 (-301)=(!v) ∧
    Flow.Gate (command p) j (run (toggle x) 4) (occupied (!v)) := by
  cases j with
  | zero =>
    change code p 0 (s 0)=_ at l
    dsimp only [input]
    rw [l]
    exact Admission.Fresh.KillPin.startGate _ _
  | succ j =>
    have h := Admission.Fresh.KillPin.gate (a.path.received j) ((a.next _).trans l)
    rw [←run_add,show Serial.writeTime j+6562=tick (j+1) by unfold tick Serial.writeTime;omega] at h
    exact h

theorem zero (m : Nat) (q : State) : labelAt m q=0 ↔ q=0 := by
  unfold labelAt
  by_cases e : m=14
  · rw [if_pos e];clear e m;decide +revert +kernel
  rw [if_neg e]

theorem tag (m : Nat) (b : Bool) : labelAt m (occupied b)=occupied b := by
  unfold labelAt
  split <;> cases b <;> rfl

theorem Execution.contact (a : Execution p s) (i : Nat) :
    run (input p (s 0)) (atStep i) (-300)=false ↔ s i=0 := by
  have v := (raw a (3*i)).1
  simp [atStep,v,(triple p s i).1,code,zero]

theorem Book.contact {pg : CTS.Program} (c : Book pg) (q : State) (i : Nat) :
    run (c.input q) (atStep i) (-300)=false ↔ CTS.halted (c.source q i) := by
  rw [CTS.halted,(c.tracks q i).1,c.empty]
  exact (c.execute q).contact i

theorem trigger (a : Execution p s) (l : s k=occupied v) :
    let x := run (input p (s 0)) (atStep k)
    x (-303)=v ∧ run (toggle x) 2 (-301)=(!v) ∧
    Flow.Gate (command p) (3*k) (run (toggle x) 4) (occupied (!v)) :=
  accept a _ (by rw [(triple p s k).1,l,code,tag])

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
