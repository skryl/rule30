import Rule30.BobbinLogicReturnProgram

/-! A binary word in place of the first unary register. The low
digit of the second register can choose a parallel substitution on
all its letters while regenerating all three program sections. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Memory
open Drift (Sends)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 8000

def window (b : Bool) : Tape :=
  if b then [1,0,0,0,4,0,1] else [0,0,0,0,1,0,4]

def into : Tape :=
  [0,0,0,1,1,2,1,1,2,2,3,0,0,3,2,2,2,2,0,4,3,1,4,3,1,0,0,0,3,0,0,0,0,1,1,1,1]

def out : Tape :=
  [1,0,0,1,3,3,1,3,3,1,1,1,4,2,2,3,4,1,0,0,0,0,2,2,2,1,2,1,2,1,1,1,0,1,0,0,0,0]

theorem inPhase (b : Bool) : Sends (mode b) into (window b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem outPhase (b : Bool) : Sends (window b) out (mode b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

abbrev Tail := Bool → Tape

def path (t : Tail) : Path := ⟨List.replicate 14 0,window,t⟩

def route (t : Tail) (a c : Banks) : Banks :=
  ⟨edge caller (path t) west into a.front c.front,
   edge (path t) operand out east a.center c.center,
   edge reply reply west fromMode a.back c.back⟩

def layout (a : Banks) (w : Tape) (n : Nat) : State :=
  ⟨0,a.front++w++a.center++ticks 0 n++a.back⟩

theorem routed {t : Tail} {b : Bool} {w v : Tape} (a c : Banks) (m : Nat)
    (k : (t b).length=29)
    (h : Sends ((path t).trace b) w ((path t).trace b) v) :
    turns (layout (route t a c) w (5*m+b.toNat)) 50=
      layout (if b then c else a) v m := by
  have c29 : (caller.after b).length=29 := by cases b <;> rfl
  have t29 : (operand.after b).length=29 := by cases b <;> rfl
  have f := link (s:=caller) (t:=path t) a.front c.front b
    (enter b) (inPhase b) rfl (c29.trans k.symm)
  have g := link (s:=path t) (t:=operand) a.center c.center b
    (outPhase b) (leave b) rfl (k.trans t29.symm)
  have l := link (s:=reply) (t:=reply) a.back c.back b
    (enter b) (rewind b) rfl (by cases b <;> rfl)
  have j := fifty ((((f.join h).join g).join (active b m)).join l)
  cases b <;> exact j

def symbol (x : Bool) : Digit := if x then 2 else 0
def text (w : Word) := w.map symbol

def morph (b x : Bool) : Word := if b=x then [b,!b] else [b]
def rewrite (b : Bool) (w : Word) := w.flatMap (morph b)
def transform (b : Bool) : Tape :=
  if b then [4,4,4,4,0]++List.replicate 24 0 else [4,3,0]++List.replicate 26 0

theorem letter (b x : Bool) :
    Sends ((path transform).trace b) [symbol x] ((path transform).trace b)
      (text (morph b x)) := by
  apply Reel.sound
  cases b <;> cases x <;> decide +kernel

theorem letters (b : Bool) (w : Word) :
    Sends ((path transform).trace b) (text w) ((path transform).trace b)
      (text (rewrite b w)) := by
  induction w with
  | nil => exact Sends.empty _
  | cons x w ih =>
    rw [rewrite,List.flatMap_cons,text,text,List.map_append]
    exact (letter b x).join ih

theorem update (a c : Banks) (b : Bool) (m : Nat) (w : Word) :
    turns (layout (route transform a c) (text w) (5*m+b.toNat)) 50=
      layout (if b then c else a) (text (rewrite b w)) m :=
  routed a c m (by cases b <;> rfl) (letters b w)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Memory
