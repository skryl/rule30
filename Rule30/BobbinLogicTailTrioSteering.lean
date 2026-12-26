import Rule30.BobbinLogicTailTrioRecharge

/-! Read the exposed two- or seven-label strip before a payload.
Both branches keep the payload, select both of its new flanks and
set a chosen rear cursor. The two histories close on the FIFO. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering
open Drift (Sends convert realizes)
open Action (rep)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def active : Tape := [0,2,3,4,4,4,4,4,1]
def reset : Tape := [3,0]

theorem charge (n : Nat) :
    Sends active (rep (strip true) n) active (rep (strip false) n) ∧
    Sends reset (rep (strip false) n) reset (rep (strip true) n) := by
  constructor <;> apply Scale.copies <;> apply Reel.sound <;> decide +kernel

def signal (b : Bool) := index (!b)
def left (b : Bool) : Tape := if b then [0,0,1,3,2,2,3] else [1,1,2,0,3,4,0]
def right (b : Bool) : Tape := if b then [0,1,2,2,2,2,4] else [1,2,4,3,4,0,0]
def lastStep (b : Bool) : Digit := if b then 4 else 0
def start (b : Bool) : Tape := 0::0::right b
def through (b : Bool) := 0::(left b ++ [lastStep b])

def openPort : Tape := [0,0,1,1,1,4,1,0,0,2,2,2]
def closePort : Tape := [2,0,1,1,1,2,2,2,2,0,2,2,1,1,1,1,0,0,0,1,1,1,1,2]

theorem check (b : Bool) :
    Sends (start b) (strip b) (through b) [] ∧
    Sends (left b) openPort (pulse (signal b)) [] ∧
    Sends (pulse (signal b)) closePort (right b) [] := by
  refine ⟨?_,?_,?_⟩ <;> apply Reel.sound <;> decide +revert +kernel

def choice (x y : Bool → Digit) (f : Bool → Tape) (i : Site) : Tape :=
  let b := decide (i=0)
  convert [x b] [y b] (f b)

theorem pick (x y : Bool → Digit) (f : Bool → Tape) (b : Bool) :
    Sends (pulse (signal b) ++ [x b]) (select (choice x y f))
      (pulse (signal b) ++ [y b]) (f b) := by
  have q := choose (signal b) (choice x y f)
  rw [choice,show decide (signal b=0)=b by cases b <;> decide] at q
  exact q.thenRun (realizes _ _ _ rfl)

def west (i : Digit) (f : Bool → Tape) :=
  convert [0] [i] (openPort ++ select (choice lastStep (fun _ => 0) f) ++ leftLink)

def east (i : Digit) (p : Bool → Digit) (g : Bool → Tape) :=
  convert [i] [0] (rightLink ++ select (choice (fun _ => 0) p g) ++ closePort)

def mid (i : Digit) (b : Bool) := i::(history (signal b) ++ rest 0)

theorem ports (i : Digit) (f g : Bool → Tape) (p : Bool → Digit) (b : Bool) :
    Sends (through b) (west i f) (mid i b) (f b) ∧
    Sends (mid i b) (east i p g) (0::(right b ++ [p b])) (g b) := by
  obtain ⟨_,l,r⟩ := check b
  obtain ⟨a,z⟩ := connect (signal b) (admissible (!b))
  have h := ((l.thenRun (Sends.empty [lastStep b])).join
    (pick lastStep (fun _ => 0) f b)).join (a.thenRun (Sends.empty [0]))
  have t := ((z.thenRun (Sends.empty [0])).join
    (pick (fun _ => 0) p g b)).join (r.thenRun (Sends.empty [p b]))
  rw [List.nil_append,List.append_nil] at h t
  exact ⟨(realizes [0] [i] _ rfl).thenRun h,(realizes [i] [0] _ rfl).thenRun t⟩

def frame (f g : Bool → Tape) (b : Bool) (u : Tape) := f b ++ u ++ g b
def input (i : Digit) (f g : Bool → Tape) (p : Bool → Digit) (u : Tape) :=
  west i f ++ u ++ east i p g

theorem route (i : Digit) (f g : Bool → Tape) (p : Bool → Digit) (b : Bool)
    {u : Tape} {v : Word} (e : Sends [i] u [i] (v.map code)) :
    turns (board (strip b ++ input i f g p u) 0) 9 =
      (⟨p b,frame f g b (v.map code)⟩ : State) := by
  obtain ⟨a,z⟩ := ports i f g p b
  have c := (check b).1.join ((a.join (e.thenRun (bank (signal b) 0 v))).join z)
  rw [List.nil_append] at c
  have h := Scale.closes (p:=0) (q:=p b) (i:=start b)
    (a:=strip b ++ input i f g p u) (congrArg (List.cons 0) c.1)
  rw [show (start b).length=9 by cases b <;> rfl] at h
  exact h.trans (congrArg (fun x => (⟨p b,x⟩ : State)) c.2)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering
