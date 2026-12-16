import Rule30.CyclicScanBobbinCircuitTiming
import Rule30.CyclicScanBobbinCircuitGate

/-! The neutral four-sweep gate and its timing corrections. Each cost counts all generated raw queue lengths including the fourth. Each correction leaves no ones for the next sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
open HiddenTile.Ivy.Fifo (Word line)
open Slot Gate
set_option Elab.async false

/-- The gate proper. The small constant prefix and suffix supply a
fourth sweep that passes the logical result to a fresh 3. -/
def action (g : Gate) :=
  [fixed 3,fixed 1,fixed 0,fixed 3,fixed 3,fixed 1,fixed 1,fixed 4,fixed 0,
    fixed 0,fixed 0,fixed 0,fixed 3,fixed 3] ++ g.plan ++
  [fixed 3,fixed 3,fixed 4,fixed 2,fixed 2,fixed 0,fixed 0,fixed 2,fixed 2,
    fixed 2,fixed 3,fixed 3,fixed 3]

/-- Five channels computing a AND (NOT b). The four-sweep result
contains no one positions, even when all five have fired. -/
def channel := [fixed 3,fixed 1,fixed 0,fixed 0,first,first,fixed 0,fixed 0,fixed 0,
    fixed 3,fixed 3,first,first,first,fixed 0,first,second,second,
    second,second,fixed 0,first,first,second,second,second,second,
    fixed 1,first,first,first,second,second,fixed 1,fixed 1,first,
    first,fixed 1,fixed 1,first,first,fixed 0,fixed 0,fixed 3,fixed 3]

def five (l : List Slot) := l ++ l ++ l ++ l ++ l

def equalizer := [fixed 3,fixed 1,fixed 0,fixed 0,fixed 0,first,first,fixed 0,fixed 0,
    second,second,fixed 0,fixed 0,fixed 0,fixed 0,fixed 0,fixed 3,fixed 3,
    second,second,second,fixed 0,fixed 0,first,first,first,fixed 0,
    fixed 0,fixed 3,fixed 3]

def short := [fixed 3,fixed 1,first,first,fixed 0,fixed 0,fixed 0,fixed 0,fixed 0,
    fixed 3,fixed 3,first,first,first,fixed 0,fixed 0,fixed 0,fixed 0,
    fixed 3,fixed 3]

def raw (xs : List Slot) (a b : Bool) := xs.flatMap (Slot.emit (pulse a) (pulse b))

def Bill (xs : List Slot) (a b : Bool) (w : Tape) (t : Nat) :=
  Runs 4 (raw xs a b) w ∧ paid 4 (raw xs a b)=t

def four (a b : Bool) (t00 t01 t10 t11 : Nat) :=
  if a then (if b then t11 else t10) else (if b then t01 else t00)

def actionCost (g : Gate) (a b : Bool) := match g with
  | both => four a b 330 335 320 335
  | neither => four a b 320 320 355 365

set_option maxRecDepth 16000
set_option maxHeartbeats 15000000

theorem acted (g : Gate) (a b : Bool) :
    Bill (action g) a b (pulse (g.result a b)) (actionCost g a b) := by
  cases g <;> cases a <;> cases b <;> simp only [Bill,Runs] <;> decide +kernel

theorem equalized (a b : Bool) : Bill equalizer a b [] (four a b 145 125 125 155) := by
  cases a <;> cases b <;> simp only [Bill,Runs] <;> decide +kernel

theorem shortened (a b : Bool) : Bill short a b [] (if a then 70 else 90) := by
  cases a <;> cases b <;> simp only [Bill,Runs] <;> decide +kernel

theorem lengthened (a b : Bool) : Bill (five [first]) a b [] (if a then 5 else 0) := by
  cases a <;> cases b <;> simp only [Bill,Runs] <;> decide +kernel

theorem channeled (a b : Bool) :
    Runs 3 (raw channel a b) (pulse (a && !b)) ∧
      paid 3 (raw channel a b)=four a b 145 155 140 145 := by
  cases a <;> cases b <;> simp only [Runs] <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Sync
