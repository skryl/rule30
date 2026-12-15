import Rule30.DoubleTapePentFrontAlarm

/-!
Every newly written command can be changed at the physical station's
remote contact. This switches its packet transition, leaves the complete
unread program available, and preserves the scheduled first hit date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front.Alarm
open Two.Feedback
set_option Elab.async false

theorem duration_append (vs ws : Script) :
    duration (vs++ws)=duration vs+duration ws := by
  induction vs with
  | nil => simp [duration]
  | cons ps vs ih => rw [List.cons_append,duration,duration,ih,Nat.add_assoc]

theorem state_append (vs ws : Script) (q : State) :
    state (vs++ws) q=state ws (state vs q) := by
  induction vs generalizing q with
  | nil => rfl
  | cons ps vs ih => rw [List.cons_append,state,state,ih]

structure Edit where
  before : Script
  low : Program
  here : Cell
  high : Program
  later : Script
  initial : State

namespace Edit
def train (e : Edit) := e.low++e.here::e.high
def script (e : Edit) := e.before++e.train::e.later
def normal (e : Edit) := input e.script e.initial
def unit (e : Edit) := run (seed e.script e.initial) (duration e.before)
def incoming (e : Edit) := state e.before e.initial
def moment (e : Edit) := duration e.before+date e.low e.here
def room (e : Edit) := period e.train-date e.low e.here
def rest (e : Edit) := e.room+duration e.later
def position (e : Edit) := site e.low e.here+2-Remote.site (turns e.script)
def change (e : Edit) := edit e.unit e.low e.here
def altered (e : Edit) := shift (shift e.change (-2)) (Remote.site (turns e.script))
def answer (e : Edit) := next (e.low++e.here.flip::e.high) e.incoming
def result (e : Edit) := state e.later e.answer

theorem ready (e : Edit) : Ready (e.train::e.later) e.unit e.incoming :=
  Ready.advance (vs:=e.before) (ws:=e.train::e.later) (loaded _ _)

theorem time (e : Edit) : e.moment+e.rest=duration e.script := by
  have a := (balance e.train).1
  unfold train at a
  rw [ticks_append,ticks,Cell.ticks] at a
  rw [moment,rest,room,script,duration_append,duration]
  unfold train date Cell.date
  omega

theorem pin (e : Edit) : run e.normal e.moment e.position=
    (e.here.digit ^^ active (eval e.low (label e.incoming))) := by
  have b := Front.pin (us:=e.low) (p:=e.here) (ps:=e.high) (y:=path e.later)
    e.ready.1 e.ready.2
  rw [normal,input,start,Remote.translated,Remote.translated,shift,shift,moment,run_add,
    show e.position+Remote.site (turns e.script)+ -2=site e.low e.here by unfold position;omega]
  exact b

theorem single (e : Edit) (j : Int) :
    e.altered j≠run e.normal e.moment j ↔ j=e.position := by
  rw [normal,input,start,Remote.translated,Remote.translated,shift,shift,moment,run_add,
    altered,shift,shift,change,unit,edit_single,position]
  omega

theorem returned (e : Edit) : Ready e.later (run e.change e.room) e.answer :=
  returned_edit (us:=e.low) (p:=e.here) (ps:=e.high) (y:=path e.later)
    e.ready.1 e.ready.2

theorem terminal (e : Edit) :
    Remote.Terminal (shift e.change (-2)) e.rest (Rewrite.active e.result) := by
  have a := e.returned.done
  constructor
  · rw [Remote.translated,rest,run_add]
    have b := a.loaded
    rwa [Remote.translated] at b
  · rw [Remote.translated,rest,run_add]
    have b := a.flag
    rwa [Remote.translated] at b
  rw [Remote.translated,rest,run_add]
  have b := a.high
  rwa [Remote.translated] at b

theorem limit (e : Edit) : Remote.index e.rest≤turns e.script := by
  have := e.time
  unfold Remote.index turns
  unfold Remote.index
  omega

theorem first (e : Edit) (t : Nat) :
    Remote.First e.altered t ↔ e.moment+t=delay e.script ∧ e.result=0 := by
  rw [altered,e.terminal.first e.limit]
  have c : delay e.script=e.moment+Remote.date e.rest (turns e.script) := by
    have := e.time
    unfold delay Remote.date
    omega
  rw [c,Nat.add_left_cancel_iff]
  simp [Rewrite.active]

theorem detect (e : Edit) : Remote.alarm.eventually e.altered ↔ e.result=0 := by
  rw [altered,e.terminal.eventually e.limit]
  simp [Rewrite.active]

theorem before_quiet (e : Edit) (t : Nat) (lt : t<e.moment) :
    ¬Remote.alarm.fires (run e.normal t) := by
  intro f
  have a := ((Alarm.terminal e.script e.initial).sound (Nat.le_refl _) f).1
  have := e.time
  unfold Remote.date at a
  omega

end Edit
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front.Alarm
