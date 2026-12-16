import Rule30.PentaVeilFace
import Rule30.HiddenTileIvyTape

/-! One time-independent moving reader. After the start it receives
only the current date, the fixed table and the orbit. The first
visit chooses the appendant. On a write, an intermediate row supplies
one physical mask bit per written symbol, before the next opening. -/
namespace Rule30.Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy
set_option Elab.async false

def board (q : Panel) (w : List Bool) : Row := q.stream (install q w)
def start (m : Nat) := 2*R m

def readAt (t : Nat) := t+8^(cursor t)
def head (q : Panel) (x : Row) (t : Nat) :=
  q.after x (readAt t) (q.tap (rank (cursor t)))

def due (m e L : Nat) := period (e+L-1)-base m
def keyAt (q : Panel) (x : Row) (m e L : Nat) : Key :=
  fun j => q.after x (due m e L) (q.tap (rank (e+j)))

def fee (c : Nat) := if c=4 then 3 else 1
def issue (p : CTS.Program) (k : Nat) (d : Bool) : List Bool :=
  if d then Fifo.table p k else []
def write (p : CTS.Program) (q : Panel) (x : Row) (t : Nat) :=
  issue p (cursor t) (head q x t)

def advance (p : CTS.Program) (q : Panel) (x : Row) (t : Nat) :=
  let v := write p q x t
  let M := keyAt q x (origin t) (width t) v.length
  t + 8^(cursor t)*fee (front t) + 8^(width t)*paint 0 M v

def opening (p : CTS.Program) (q : Panel) (x : Row) (m : Nat) : Nat → Nat
  | 0 => start m
  | k+1 => advance p q x (opening p q x m k)

def whenAt (p : CTS.Program) (q : Panel) (w : List Bool) (k : Nat) :=
  opening p q (board q w) w.length k

theorem uniform (p : CTS.Program) (q : Panel) (w : List Bool) :
    whenAt p q w 0=2*R w.length := rfl

theorem literal (q : Panel) (x : Row) (t : Nat) :
    head q x t = run x (q.P*readAt t)
      (q.tap (rank (cursor t))+↑(q.P*readAt t)) := rfl

theorem key_literal (q : Panel) (x : Row) (m e L j : Nat) :
    keyAt q x m e L j = run x (q.P*due m e L)
      (q.tap (rank (e+j))+↑(q.P*due m e L)) := rfl

end Rule30.Penta.Veil
