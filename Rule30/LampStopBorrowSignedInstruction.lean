import Rule30.LampStopBorrowSignedFinish
import Rule30.GridRevisitPhaseForkWakeSubtractRoundPlan

/-!
A register bit selects two independent command bits. An opcode turns
the direction and the endpoint test into the next register bit. The
word itself is compiled once and shared across the two branches.
-/
namespace Rule30.LampStop.Borrow.Signed
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open Triple (trim line advance process follow trimmed route partial_line)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round (Stock)
open Command (Op gate)

structure Instruction where
  low : Setting
  high : Setting
  data : List Bool
  opcode : Op

namespace Instruction

variable (a : Instruction)

def selected (c : Bool) := choose a.low a.high c
def sign (c : Bool) := direction (a.selected c)
def enable (c : Bool) := enabled (a.selected c)
def carryOut (c : Bool) := flag (a.sign c) (a.enable c) a.data
def value (c : Bool) := gate a.opcode (a.carryOut c) (a.sign c)
def clock := 32+4*a.data.length
def stock : Stock := ⟨reset a.low a.high ++ program a.data ++ footer a.opcode,pad a.opcode⟩

theorem timing :
    a.stock.body.length+a.stock.lanes.length=a.clock ∧ a.stock.lanes.length=7 := by
  simp [stock,clock];omega

theorem emission (v : List Digit) :
    a.stock.emit v=reset a.low a.high ++ (program a.data ++ tail a.opcode v) := by
  simp [stock,Stock.emit,tail,List.append_assoc]

variable {x : Row} {j : Int} {c : Bool} {v : List Digit}

theorem live (p : Port x j c (a.stock.emit v)) :
    Ready x j 17 (a.sign c) (a.enable c) a.data (tail a.opcode v) := by
  rw [emission] at p
  exact arm p

theorem step (p : Port x j c (a.stock.emit v)) :
    Port (run x a.clock) (j+14-↑a.clock) (a.value c) v := by
  obtain ⟨e,f⟩ := (a.live p).done
  have u := Signed.exit e f
  rw [show 17+4*a.data.length+15=a.clock by unfold clock;omega] at u
  exact u

theorem end_bit (p : Port x j c (a.stock.emit v)) :
    run x a.clock (j+14-↑a.clock+1)=a.value c :=
  (a.step p).state

theorem boundary (c : Bool) :
    a.carryOut c=true ↔ a.enable c=true ∧
      (if a.sign c then number a.data+1=2^a.data.length else number a.data=0) :=
  endpoint _ _ _

end Instruction

def bidirectional (w : List Bool) (k : Op) : Instruction := ⟨1,3,w,k⟩

theorem direction_chooses (w : List Bool) (k : Op) (c : Bool) :
    let a := bidirectional w k
    a.sign c=c ∧ a.enable c=true ∧
    (a.carryOut c=true ↔ if c then number w+1=2^w.length else number w=0) ∧
    a.value c=gate k (a.carryOut c) c := by
  intro a
  have e : a.sign c=c := by cases c <;> simp [a,Instruction.sign,Instruction.enable,Instruction.selected,bidirectional,choose,direction,enabled] <;> decide
  have f : a.enable c=true := by cases c <;> simp [a,Instruction.sign,Instruction.enable,Instruction.selected,bidirectional,choose,direction,enabled] <;> decide
  refine ⟨e,f,?_,by rw [Instruction.value,e];rfl⟩
  rw [Instruction.boundary,e,f];simp [a,bidirectional]

end Rule30.LampStop.Borrow.Signed
