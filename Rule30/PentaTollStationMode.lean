import Rule30.PentaTollStationMute
import Rule30.PentaTollChart

/-! Every physical pass has the same input pin and output pin,
site −1. Entry consumes a bit. A report mode holds one packet in
state 2. Low and high modes select the indicated input phase, and
the quiet mode suppresses unselected child pulses on the row. -/
namespace Rule30.Penta.Toll.Station
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Five (Device Held)
open Chart (Pair)
set_option Elab.async false

inductive Mode where
  | entry | report | low | high | quiet
  deriving DecidableEq

namespace Mode

def addr (m : Mode) (p : Pair) : Five.State :=
  if m=entry ∨ !p.2 then (if p.1 then 1 else 0)
  else match m with
  | report => if p.1 then 3 else 2
  | low => if p.1 then 3 else 4
  | _ => if p.1 then 4 else 3

def pin (m : Mode) (p : Pair) := (m==entry) && p.2
def echo (m : Mode) (p : Pair) := match m with
  | low => p.2 && !p.1
  | high => p.2 && p.1
  | _ => false
def alarm (m : Mode) (p : Pair) := (m==report) && p.2 && !p.1

def left := (Device.ask false).seq (Device.key 0)
def right := Device.keys [0,0,0]

def list (m : Mode) (b : Bool) : List Nat :=
  if m=quiet then muted++left.tape else Five.commands b++right.tape

def image (m : Mode) (p : Pair) : Five.State :=
  if m=quiet then left.action (result (m.addr p))
  else right.action (Five.act (m.pin p) (m.addr p))

theorem count (m : Mode) (b : Bool) : (m.list b).length=9 := by
  rw [list];split <;> rfl

theorem guarded (m : Mode) (b : Bool) : (m.list b).all Dense.safe=true := by
  rw [list]
  split
  · rw [List.all_append,safe,left.safe];rfl
  rw [List.all_append,Five.safe,right.safe];rfl

theorem distinct (m : Mode) : Chart.Valid m.image := by
  intro p
  rcases p with ⟨_|_,_|_⟩ <;> cases m <;> decide +kernel

theorem marked (m : Mode) (p : Pair) : m.addr p=2 ↔ m.alarm p=true := by
  rcases p with ⟨_|_,_|_⟩ <;> cases m <;> decide

theorem lit (m : Mode) (p : Pair) (g : m≠quiet) :
    bulb (Five.code (m.pin p)) (m.addr p)=m.echo p := by
  rcases p with ⟨_|_,_|_⟩ <;> cases m <;> first | contradiction | decide +kernel

variable {x y : Row} {m : Mode} {p : Pair}

theorem header (h : Held x (Dense.load (m.list (m.pin p)) y) (m.addr p)) :
    x (-1)=m.pin p ∧ run x 8 (-1)=m.echo p ∧
    Held (Recurrent.frame x 9) y (m.image p) := by
  rw [list] at h
  rw [image]
  by_cases g : m=quiet
  · subst m
    rw [if_pos rfl,Device.tape_append] at h
    have a : quiet.addr p≠2 := by rw [Ne,marked];simp [alarm]
    obtain ⟨z,q⟩ := Station.quiet h a
    have r := left.run (closed h a)
    rw [←Recurrent.frame_add] at r
    rw [if_pos rfl]
    exact ⟨z,q,r⟩
  rw [if_neg g,Device.tape_append] at h
  obtain ⟨z,q⟩ := shows (b:=m.pin p) (y:=Dense.load right.tape y) h
  have r := right.run (Five.Held.next (b:=m.pin p) h)
  rw [←Recurrent.frame_add] at r
  rw [if_neg g]
  exact ⟨z,q.trans (lit m p g),r⟩

end Mode
end Rule30.Penta.Toll.Station
