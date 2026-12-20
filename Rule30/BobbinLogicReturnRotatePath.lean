import Rule30.BobbinLogicReturnRotate
import Rule30.BobbinLogicTailTrioBranch

/-! One clock reads the low digit of the first register. Independently
chosen scale factors are applied to both populations. The second one
acquires the encoding of an active register, ready for the next call. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
open Action (rep)
open Drift (Sends)
open Tail
open Tail.Trio.Branch (factor add eval)
open Pressure.Short (active unit digit grow)
set_option Elab.async false
set_option maxRecDepth 14000

abbrev Op := Option Factor.Op

structure Arm where
  front : Op
  rear : Op

abbrev Code := Bool → Arm

def meter : Op → Tape
  | none => Trio.Branch.dropAll
  | some op => Factor.clock op.scale

theorem through (o : Op) : Sends (meter o) [2] (meter o) (rep [2] (factor o)) := by
  cases o with
  | none => exact Trio.Branch.erase
  | some op => exact Factor.multiply _

def firstCost (b : Bool) (a : Arm) :=
  (Pressure.Short.start (some b)).length+(Factor.bridge b).length+(meter a.front).length

def secondCost (a : Arm) := 6+(meter a.rear).length+grow.length

def cost (b : Bool) (a : Arm) := max (firstCost b a) (secondCost a)
def duration (d : Code) := max (cost false (d false)) (cost true (d true))

def finish (d : Code) (b : Bool) :=
  Factor.bridge b ++ idle (duration d-firstCost b (d b)) ++ meter (d b).front

def passive (d : Code) (b : Bool) :=
  idle (duration d-secondCost (d b)) ++ meter (d b).rear ++ grow

def input (d : Code) (b : Bool) := Pressure.Short.start (some b) ++ finish d b
def out (d : Code) (b : Bool) := active (some b) ++ finish d b
def mid (d : Code) (b : Bool) := Memory.pulse b ++ passive d b
def leave (d : Code) (b : Bool) := (Pressure.Short.start (some b)).tail ++ finish d b ++ [1]

def fromBit (d : Code) (b : Bool) := (active (some b)).drop 6 ++ finish d b
def toBit (d : Code) (b : Bool) := (Pressure.Short.start (some b)).tail.drop 6 ++ finish d b ++ [1]

theorem covers (d : Code) (b : Bool) : cost b (d b) ≤ duration d := by
  cases b
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

theorem timing (d : Code) (b : Bool) : (input d b).length=duration d := by
  have p := covers d b
  simp only [input,finish,List.length_append,idle,List.length_replicate]
  unfold cost firstCost at *
  omega

theorem positive (d : Code) : 0<duration d := by
  have p := covers d false
  unfold cost firstCost at p
  have a : 0<(Pressure.Short.start (some false)).length := by decide
  omega

theorem fits (d : Code) (b : Bool) :
    (fromBit d b).length=(passive d b).length ∧ (passive d b).length=(toBit d b).length := by
  have h : ((active (some b)).drop 6).length+6=(Pressure.Short.start (some b)).length ∧
      ((Pressure.Short.start (some b)).tail.drop 6).length+7=(Pressure.Short.start (some b)).length := by
    cases b <;> exact ⟨rfl,rfl⟩
  have p := covers d b
  have t := timing d b
  simp only [fromBit,toBit,input,passive,List.length_append,idle,List.length_replicate,
    List.length_cons,List.length_nil] at t ⊢
  unfold cost secondCost at *
  omega

theorem head (d : Code) (b : Bool) (x : Nat) :
    Sends (input d b) (rep unit (5*x+digit b)) (out d b)
      (rep [2] (factor (d b).front*x)) := by
  have h := (Pressure.Short.head b).thenRun (Sends.empty (finish d b))
  have a := (((Pressure.Short.body b).thenRun (Factor.single b)).thenRun
    (Tail.fixed (duration d-firstCost b (d b)))).thenRun (through (d b).front)
  rw [Nat.add_comm,rep.add,rep.mul,rep.mul]
  apply h.join
  apply Scale.copies
  simpa only [out,finish,List.append_assoc] using a

theorem tail (d : Code) (b : Bool) (y : Nat) :
    Sends (mid d b) (rep [2] y) (mid d b) (rep unit (factor (d b).rear*y)) := by
  have a : Sends (Memory.pulse b) [2] (Memory.pulse b) [2] := by
    cases b <;> exact ⟨rfl,rfl⟩
  have k := (((Tail.fixed (duration d-secondCost (d b))).thenRun (through (d b).rear)).thenRun
    (Scale.copies Pressure.Short.transfer _))
  rw [rep.mul]
  exact Scale.copies (a.thenRun k) _

theorem closes (d : Code) (b : Bool) : 3::leave d b=input d b++[1] := by
  cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
