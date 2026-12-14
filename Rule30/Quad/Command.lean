import Rule30.Quad.Growth

/-!
Eight interchangeable commands on a stationary 272-tick loop.
The first input is the complement of site 6. The second is site 7.
Sites 1 to 5 are zero, with unrestricted exterior above the inputs.
-/
namespace Rule30.Quad.Command
open Motion (Left Script Tape)
open Compact (processor driver)
open ReturnMemory (Out departing)
open Center.Cycle (Member mask)
open Center.Masks (repeatBlock)

inductive Op where
  | clear
  | erase
  | both
  | keep
  | invert
  | nand
  | imply
  | set
  deriving DecidableEq, Repr

def apply (op : Op) (p q : Bool) := match op with
  | .clear => false
  | .erase => p && !q
  | .both => p && q
  | .keep => p
  | .invert => !p
  | .nand => !(p && q)
  | .imply => !p || q
  | .set => true

def bits (op : Op) : Nat × Nat := match op with
  | .clear => (0xf0,0)
  | .erase => (0xd8,0)
  | .both => (0xb0,0)
  | .keep => (0xf1,0xe)
  | .invert => (0xbc,0)
  | .nand => (0xf4,8)
  | .imply => (0xd2,0xc)
  | .set => (0xde,0)

def issue (op : Op) := Motion.words 8 (bits op).1 (bits op).2
def recover := Motion.words 27 0x549fffd 0x240000
def head (v : Tape) := Motion.code v recover
def plan (v : Tape) := departing (head v) 21
def sensor (v : Tape) := Adapter.entry (driver.run (plan v))
def controller (op : Op) (v : Tape) := Motion.code (sensor v) (issue op)

def active (p : Bool) := repeatBlock 64 (2^(32*(!p).toNat)) 7
def pins (p q : Bool) := repeatBlock 128 (2^(32*(!p).toNat+64*q.toNat)) 6

structure Input (x : Row) (v : Tape) (p : Bool) : Prop where
  left : Left x 0 v
  low : Member x 0 13 (active p)

theorem length (op : Op) : (issue op).length=8 := List.length_ofFn
theorem top (v : Tape) : head v 0=true := rfl

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem covered (p : Bool) : ReturnMemory.outgoing (!p) &&&
    Motion.scan 13 (active p) recover=ReturnMemory.outgoing (!p) :=
  by decide +revert +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem test (op : Op) (p q : Bool) :
    pins p q &&& Motion.scan 13 (mask 13 false (apply op p q)) (issue op)=pins p q :=
  by cases op <;> decide +revert +kernel

variable {x : Row} {p q : Bool} {v : Tape} {op : Op}

theorem arrive (l : Left x 0 (head v)) (r : Out x 0 (!p)) :
    Input (run x 27) v p := by
  have z := Motion.Left.execute (qs:=recover) (y:=v) l (by decide : 0<13)
    (Motion.restrict r (covered p))
  exact ⟨z.1,z.2⟩

end Rule30.Quad.Command
