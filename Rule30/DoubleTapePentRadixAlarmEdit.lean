import Rule30.DoubleTapePentRadixAlarm

/-!
A one-site intervention at any quotient command of an exactly
divisible word prevents every hit of the fixed terminal detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Alarm
open Prime (Reg Word val)
set_option Elab.async false

theorem time_append (us ps : List Pass) :
    time (us++ps)=time us+time ps := by
  induction us with
  | nil => simp [time]
  | cons p us ih => rw [List.cons_append,time,time,ih,Nat.add_assoc]

theorem final_append (us ps : List Pass) (q : Reg) :
    final (us++ps) q=final ps (final us q) := by
  induction us generalizing q with
  | nil => rfl
  | cons p us ih => rw [List.cons_append,final,final,ih]

structure Change where
  before : List Pass
  here : Pass
  later : List Pass
  initial : Reg

namespace Change

def script (e : Change) := e.before++e.here::e.later
def altered (e : Change) := e.before++e.here.flip::e.later
def original (e : Change) := input e.script e.initial
def head (e : Change) := run (seed e.script e.initial) (time e.before)
def state (e : Change) := final e.before e.initial
def moment (e : Change) := time e.before+e.here.date
def remaining (e : Change) := e.here.period-e.here.date+time e.later
def position (e : Change) := e.here.site+2-Remote.site (count e.script)
def edit (e : Change) := e.here.edit e.head
def board (e : Change) := shift (shift e.edit (-2)) (Remote.site (count e.script))

theorem installed (e : Change) : e.here.Installed e.head (tape e.later) e.state :=
  Open.advance (us:=e.before) (ps:=e.here::e.later) (loaded _ _)

theorem duration (e : Change) : e.moment+e.remaining=time e.script := by
  rw [moment,remaining,script,time_append,time]
  unfold Pass.period Pass.date
  omega

theorem single (e : Change) (j : Int) :
    e.board j≠run e.original e.moment j ↔ j=e.position := by
  rw [original,input,beginRow,Remote.translated,Remote.translated,shift,shift,moment,run_add,
    board,shift,shift,edit,head,Pass.single,position]
  omega

theorem terminal (e : Change) :
    Remote.Terminal (shift e.edit (-2)) e.remaining
      (Rewrite.active (mode (final e.altered e.initial))) := by
  have a : Open e.later (run e.edit (e.here.period-e.here.date))
      (e.here.flip.dest e.state) := e.installed.returned
  have h := a.terminal
  rw [altered,final_append,final]
  constructor
  · rw [Remote.translated,remaining,run_add]
    have c := h.loaded
    rwa [Remote.translated] at c
  · rw [Remote.translated,remaining,run_add]
    have c := h.flag
    rw [Remote.translated] at c
    exact c
  rw [Remote.translated,remaining,run_add]
  have c := h.high
  rwa [Remote.translated] at c

theorem first (e : Change) (t : Nat) :
    Remote.First e.board t ↔
      e.moment+t=arrival e.script ∧ final e.altered e.initial=Prime.empty := by
  have a := e.duration
  have h : Remote.index e.remaining≤count e.script := by
    unfold count Remote.index
    omega
  have c : arrival e.script=e.moment+Remote.date e.remaining (count e.script) := by
    unfold arrival Remote.date
    omega
  rw [board,e.terminal.first h,c,Nat.add_left_cancel_iff]
  simp [Rewrite.active,zero]

theorem eventually (e : Change) :
    Remote.alarm.eventually e.board ↔ final e.altered e.initial=Prime.empty := by
  have a := e.duration
  have h : Remote.index e.remaining≤count e.script := by
    unfold count Remote.index
    omega
  rw [board,e.terminal.eventually h]
  simp [Rewrite.active,zero]

theorem quiet (e : Change) (t : Nat) (lt : t<e.moment) :
    ¬Remote.alarm.fires (run e.original t) := by
  intro f
  have a := ((Alarm.terminal e.script e.initial).sound (Nat.le_refl _) f).1
  have := e.duration
  unfold Remote.date at a
  omega

end Change

def toggle (k : Nat) (ys : Word) (b : Bool) (xs : Word) : Change :=
  ⟨digits k true ys,⟨k,true,b⟩,digits k true xs,Prime.empty⟩

theorem suppress (k : Nat) (ys : Word) (b : Bool) (xs : Word) (h : 3∣val (ys++b::xs)) :
    let e := toggle k ys b xs
    Remote.alarm.eventually e.original ∧
    (∀ t<e.moment, ¬Remote.alarm.fires (run e.original t)) ∧
    ¬Remote.alarm.eventually e.board := by
  let e := toggle k ys b xs
  have a : e.script=digits k true (ys++b::xs) := by
    rw [digits,List.map_append,List.map_cons];rfl
  have z : e.altered=digits k true (ys++(!b)::xs) := by
    rw [digits,List.map_append,List.map_cons];rfl
  refine ⟨?_,e.quiet,?_⟩
  · rw [Change.original,eventually,a,result]
    exact (Prime.divides _).mpr h
  rw [Change.eventually,z,result]
  exact fun r => Prime.exact_lost h ((Prime.divides _).mp r)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Alarm
