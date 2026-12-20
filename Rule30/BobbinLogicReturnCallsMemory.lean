import Rule30.BobbinLogicReturnCallsWires

/-! Read any address in twelve sweeps. There is one live data
site per bit. The selected value programs every gap concurrently
and the entire data array survives unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Cell (bit)
set_option Elab.async false

abbrev Code := Nat → Tape
abbrev Pairing := Bool → Code

def tail (f : Code) : Code := fun i => f (i+1)
def later (f : Pairing) : Pairing := fun b => tail (f b)
def here (f : Pairing) := fun b => f b 0

def place (a : Tape) (f : Code) : Code
  | 0 => a
  | i+1 => f i

def row (f : Code) : Word → Tape
  | [] => f 0
  | b::xs => f 0++bit b++row (tail f) xs

def east (first : Bool) : Nat → Pairing → Code
  | 0,f => place (eastCode first true (here f)) (fun _ => [])
  | n+1,f => place (eastCode first false (here f)) (east false n (later f))

def lookup : Nat → Nat → Pairing → Code
  | 0,n,f => place (westCode true (here f)) (east true n (later f))
  | m+1,n,f => place (westCode false (here f)) (lookup m n (later f))

theorem right (first b : Bool) (ys : Word) (f : Pairing) :
    Sends (if first then response b else eastPath b)
      (row (east first ys.length f) ys) (exit b) (row (f b) ys) := by
  induction ys generalizing first f with
  | nil => exact eastRoute first true b (here f)
  | cons d ys ih =>
    exact ((eastRoute first false b (here f)).join (eastHold b d)).join
      (ih false (later f))

theorem across (b : Bool) (xs ys : Word) (f : Pairing) :
    Sends (westPath b) (row (lookup xs.length ys.length f) (xs++b::ys))
      (exit b) (row (f b) (xs++b::ys)) := by
  induction xs generalizing f with
  | nil =>
    exact ((westRoute true b (here f)).join (readBit b)).join (right true b ys (later f))
  | cons d xs ih =>
    exact ((westRoute false b (here f)).join (westHold b d)).join (ih (later f))

def load (f : Code) (xs : Word) : State := ⟨0,row f xs⟩

theorem read (b : Bool) (xs ys : Word) (f : Pairing) :
    turns (load (lookup xs.length ys.length f) (xs++b::ys)) 12 =
      load (f b) (xs++b::ys) := by
  have g := across b xs ys f
  have h := Scale.closes (i:=westPath b) (p:=0) (q:=0)
    (a:=row (lookup xs.length ys.length f) (xs++b::ys))
    (by rw [g.1];cases b <;> rfl)
  rw [g.2,show (westPath b).length=12 by cases b <;> rfl] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
