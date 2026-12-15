import Rule30.DoubleTapePentRadixFeedback
import Rule30.DoubleTapeRemoteCode

/-!
Two independent one-cell interventions. A single fixed detector
checks both the original and altered runs at all times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake.Alarm
open Two.Feedback
set_option Elab.async false

def seed (k : Nat) (b : Bool) : Row := fun j =>
  if j< -2 then load k Five.Velocity.arm (j+2) else select (Pent.seed 4) (phase b) j
def count (k : Nat) := Remote.index (time k)
def location (k : Nat) (j : Int) := j+2-Remote.site (count k)
def board (k : Nat) (x : Row) := shift (shift x (-2)) (Remote.site (count k))
def input (k : Nat) (b : Bool) := board k (seed k b)
def arrival (k : Nat) := Remote.date (time k) (count k)
def encoder (k : Nat) := Remote.encode 46
  (fun xs => shift (seed k (xs.headD false)) (-2)) (fun _ => time k)

variable {x : Row} {b : Bool} {k t : Nat}

theorem prepared (k : Nat) (b : Bool) : Open k (seed k b) Five.Velocity.arm b := by
  refine ⟨?_,((Pent.seed_ready 4).select (phase b)).copy fun _ _ => if_neg (by omega)⟩
  intro i hi
  rw [shift,seed,if_pos (by omega),show i+ -2+2=i by omega]

theorem single (k : Nat) (j : Int) :
    input k false j≠input k true j ↔ j=location k (-2) := by
  simp only [input,board,shift,seed]
  split
  · simp [location];omega
  rw [show phase false=0 from rfl,show phase true=4 from rfl,Pent.single,location]
  omega

theorem observed (h : Arrived (run x t) Five.Velocity.arm b) :
    Remote.Terminal (shift x (-2)) t b := by
  constructor
  · rw [Remote.translated];exact h.1
  · rw [Remote.translated];exact (signal h.2).1
  rw [Remote.translated];exact (signal h.2).2

theorem terminal (k : Nat) (b : Bool) :
    Remote.Terminal (shift (seed k b) (-2)) (time k) (!b) := by
  have a := (prepared k b).arrive
  rw [(prepared k b).produced.2] at a
  exact observed a

theorem physical (k : Nat) (w : List Bool) : (encoder k).row w=input k (w.headD false) := by
  apply Remote.physical w (terminal k (w.headD false))
  intro j hi
  rw [shift,seed,if_neg (by omega),Pent.blank _ _ (by omega)]

theorem first (k : Nat) (b : Bool) (u : Nat) :
    Remote.First (input k b) u ↔ u=arrival k ∧ b=true := by
  rw [input,board,count,(terminal k b).first (Nat.le_refl _)]
  simp [arrival,count]

theorem eventually (k : Nat) (b : Bool) : Remote.alarm.eventually (input k b) ↔ b=true := by
  rw [input,board,count,(terminal k b).eventually (Nat.le_refl _)]
  simp

inductive At where | producer | operand

namespace At

def tick (a : At) (k : Nat) : Nat := match a with
  | .producer => 551
  | .operand => contact k

def pos (a : At) (k : Nat) : Int := match a with
  | .producer => -259
  | .operand => site k

def tailTime (a : At) (k : Nat) : Nat := match a with
  | .producer => 6133+period k
  | .operand => remaining k

def alter (a : At) (k : Nat) (x : Row) := match a with
  | .producer => source.edit x
  | .operand => changed k x

def changed (a : At) (k : Nat) (b : Bool) := board k (a.alter k (seed k b))

theorem length (a : At) (k : Nat) : a.tick k+a.tailTime k=time k := by
  cases a <;> simp only [tick,tailTime,contact,date,remaining,time,period] <;> omega

theorem single (a : At) (k : Nat) (b : Bool) (j : Int) :
    a.changed k b j≠run (input k b) (a.tick k) j ↔ j=location k (a.pos k) := by
  rw [changed,input,board,board,Remote.translated,Remote.translated,shift,shift,shift,shift,location]
  cases a
  · rw [tick,pos,alter,change_source];omega
  rw [tick,pos,alter,change_slot];omega

theorem terminal (a : At) (k : Nat) (b : Bool) :
    Remote.Terminal (shift (a.alter k (seed k b)) (-2)) (a.tailTime k) b := by
  apply observed
  have h := prepared k b
  cases a
  · have e := h.source_flip.2
    rwa [h.produced.2,Bool.not_not] at e
  have e := h.slot_flip.2
  rwa [h.produced.2,Bool.not_not] at e

theorem before (a : At) (k : Nat) (b : Bool) (u : Nat) (l : u<a.tick k) :
    ¬Remote.alarm.fires (run (input k b) u) := by
  intro f
  have e := ((Alarm.terminal k b).sound (Nat.le_refl _) f).1
  have := a.length k
  unfold Remote.date at e
  omega

theorem first (a : At) (k : Nat) (b : Bool) (u : Nat) :
    Remote.First (a.changed k b) u ↔ a.tick k+u=arrival k ∧ b=false := by
  have e := a.length k
  have h : Remote.index (a.tailTime k)≤count k := by unfold count Remote.index;omega
  have c : arrival k=a.tick k+Remote.date (a.tailTime k) (count k) := by
    unfold arrival Remote.date;omega
  rw [changed,board,(a.terminal k b).first h,c,Nat.add_left_cancel_iff]

theorem eventually (a : At) (k : Nat) (b : Bool) :
    Remote.alarm.eventually (a.changed k b) ↔ b=false := by
  have e := a.length k
  have h : Remote.index (a.tailTime k)≤count k := by unfold count Remote.index;omega
  exact (a.terminal k b).eventually h

end At

theorem control (a : At) (k : Nat) :
    Remote.First (input k true) (arrival k) ∧
    ¬Remote.alarm.eventually (input k false) ∧
    (∀ t<a.tick k, ¬Remote.alarm.fires (run (input k true) t)) ∧
    ¬Remote.alarm.eventually (a.changed k true) ∧
    Remote.alarm.eventually (a.changed k false) := by
  rw [first,eventually,a.eventually,a.eventually]
  exact ⟨⟨rfl,rfl⟩,by decide,a.before k true,by decide,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake.Alarm
