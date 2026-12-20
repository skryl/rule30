import Rule30.LampStopQuintFormulaBranch
import Rule30.LampStopQuintAlarmInput

/-!
A formula and a two-formula pipeline with no externally timed readout.
One fixed pattern on sites −194 through −2 is checked at every tick.
The length sets the only possible report date. A diagnostic change of
the intermediate cell affects the final event precisely when the second
formula holds. Each input occurrence still has its own action.
-/
namespace Rule30.LampStop.Quint.Formula
open Pulse.Five (Formula)
open Two.Barrington (Cycle rank target)
open Act
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {α : Type}
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter
open HiddenTile.Restart (Past)

def alarm (f : Formula α) (v : α → Bool) := Alarm.row (program f v) 1 false
def date (f : Formula α) := Dock.date (Alarm.time (turns f))

theorem fires (f : Formula α) (v : α → Bool) (t : Nat) :
    detector.fires (run (alarm f v) t) ↔ t=date f ∧ f.eval v=true := by
  rw [alarm,Alarm.fires,size,result,date]
  cases f.eval v <;> simp [branch]

theorem eventual (f : Formula α) (v : α → Bool) :
    detector.eventually (alarm f v) ↔ f.eval v=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((fires _ _ t).mp h).2
  exact fun h => ⟨date f,(fires _ _ _).mpr ⟨rfl,h⟩⟩

theorem exterior (f : Formula α) (v : α → Bool) :
    Past (alarm f v) (Alarm.cutoff (Alarm.time (turns f)) (turns f)) ∧
    ∀i,Alarm.port (Alarm.time (turns f)) (turns f)<i → alarm f v i=false := by
  have e := Alarm.exterior (program f v) 1 false
  rw [size] at e
  exact ⟨e.1,e.2.1⟩

variable {β : Type}

def pipeline (f : Formula α) (g : Formula β) (v : α → Bool) (u : β → Bool) :=
  Alarm.row (program f v ++ follow g u ++ [.p]) 1 true

def due (f : Formula α) (g : Formula β) :=
  Dock.date (Alarm.time (turns f+duration g+1))

theorem complete (f : Formula α) (g : Formula β) (v : α → Bool) (u : β → Bool) (t : Nat) :
    detector.fires (run (pipeline f g v u) t) ↔
      t=due f g ∧ (f.eval v && g.eval u)=true := by
  rw [pipeline,Alarm.accepts,List.length_append,size,append,result,
    show (follow g u).length=duration g by exact List.length_map _,due,
    ←second g u (f.eval v),decide_eq_true_eq]

def wire (f : Formula α) (g : Formula β) :=
  Alarm.port (Alarm.time (turns f+duration g+1)) (duration g+1)-4

theorem intervene (f : Formula α) (g : Formula β) (v : α → Bool) (u : β → Bool)
    (d : Bool) (t : Nat) :
    let z := run (pipeline f g v u) (30*turns f)
    z (wire f g)=f.eval v ∧
    (detector.fires (run (HiddenTile.Relay.put z (wire f g) d) t) ↔
      t+30*turns f=due f g ∧ (d && g.eval u)=true) := by
  have e := Alarm.redirect (program f v) (follow g u ++ [.p]) 1 true d (result f v) t
  have p : ∀s : State, decide (eval [.p] s=3)=true ↔ s=0 := by decide +kernel
  simp only [Alarm.edited,List.length_append,List.length_cons,List.length_nil,size,
    show (follow g u).length=duration g by exact List.length_map _,←List.append_assoc,
    append,p] at e
  rw [←decide_eq_true_eq (p:=eval (follow g u) (branch d)=0),second] at e
  simpa only [pipeline,due,wire,Nat.add_assoc] using e

end Rule30.LampStop.Quint.Formula
