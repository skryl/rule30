import Rule30.PentaTollSkew
import Rule30.PentaTollAlarm

/-! Any sequence of five-state devices of the given cost. Each
later cassette acts on the physical result of its predecessor,
and every occurrence of state 2 gets its own report. -/
namespace Rule30.Penta.Toll
open Rule30.Two.Feedback hiding period
open Rule30.Two.Feedback.Control
open Rule30.HiddenTile.Holly.Home (period)
open Five (Held State Device)
set_option Elab.async false

def device (d : Device) (h : d.cost=779) : Slot where
  load := fun y => Dense.load d.tape (skew (skew (skew y)))
  guard := by
    intro x y n g
    have u := Dense.pins d.safe (skewPins (skewPins (skewPins g)))
    rw [show d.tape.length=779 from h] at u
    rw [show 14912+n=19*779+(37+(37+(37+n))) by omega]
    exact u

theorem deviceCarries (d : Device) (h : d.cost=779) (s : State) :
    Carries (device d h) s (d.action s) := by
  intro x y g
  have r := d.run (y:=skew (skew (skew y))) g
  rw [show d.tape.length=779 from h,frame] at r
  have v := triple r
  rw [more] at v
  exact v

abbrev Devices := Nat → {d : Device // d.cost=779}
def devices (v : Devices) : Program := fun i => device (v i).val (v i).property
def applyTo (v : Devices) (s : State) : Nat → State
  | 0 => s
  | i+1 => (v i).val.action (applyTo v s i)

theorem executes (v : Devices) (s : State) : Runs (devices v) 0 (applyTo v s) := by
  intro k
  rw [Nat.zero_add]
  exact deviceCarries _ _ _

theorem reports (v : Devices) (s : State) :
    let x := row (devices v) s
    (∀k,Ready (run x (period*k)) (devices v) k (applyTo v s k)) ∧
    (∀t,heard x t ↔ ∃k,t=anchor k ∧ applyTo v s (k+1)=2) ∧
    (∀t,plate.fires (run x t) ↔ heard x t) ∧
    (∀k,run x (mark k) (-5590)=decide (applyTo v s (k+1)≠2)) := by
  have a := seed (devices v) s
  have b := executes v s
  refine ⟨fun k => ?_,a.vertical b,
    fun t => (a.spatial b t).trans (a.vertical b t).symm,a.pulse b⟩
  simpa only [Nat.zero_add] using a.after b k

end Rule30.Penta.Toll
