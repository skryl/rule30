import Rule30.LampStopBorrowTripleTests
import Rule30.GridRevisitPhaseForkWakeSubtractSelect

/-!
An instruction either carries out a scalar script job or launches the
three-stage circuit. A twenty-pair prefix selects one of five settings
in each control state. A sixth fixed command always arms all stages.
The remaining operand and the continuation do not depend on the choice.
-/
namespace Rule30.LampStop.Borrow.Triple.Chain
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Reset
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay

inductive Start where
  | choose (low high : Choice)
  | all

def Start.code : Start → List Digit
  | .choose a b => select a b
  | .all => allThree

abbrev Controls := Bool × Bool × Bool
def Start.set : Start → Bool → Controls
  | .choose a b,c =>
    let d := Reset.choose a b c
    (d.g,d.h,d.r)
  | .all,_ => (true,true,true)

@[simp] theorem start_length (s : Start) : s.code.length=20 := by
  cases s with
  | all => rfl
  | choose a b => exact Reset.size a b

variable {x : Row} {j : Int} {c : Bool} {v : List Digit}
variable {m : Mode} {s : Start} {w : List Bool}

theorem arm (h : Port x j c (s.code++v)) :
    let (g,b,r) := s.set c
    Reads x (j-1) 20 v ∧ Valid g b r ∧ trim (line x j 20 9)=key g b r := by
  cases s with
  | all =>
    have e := constant h
    exact ⟨e.1,fun _ => rfl,e.2⟩
  | choose a b =>
    have e := selected h
    have f (d : Choice) : Valid d.g d.h d.r := by cases d <;> unfold Valid <;> decide
    exact ⟨e.1,f _,e.2⟩

def test (s : Start) (m : Mode) (w : List Bool) (c : Bool) :=
  let (g,h,r) := s.set c
  m.value g h r w

theorem execute (h : Port x j c (s.code++m.code w v)) :
    let (g,b,r) := s.set c
    Ready x j 20 g b r w ∧
    Port (run x (m.time 20 w)) (m.place j 20 w) (test s m w c) v := by
  obtain ⟨a,p,e⟩ := arm h
  exact connected a p e

inductive Job where
  | scalar (a : Script.Job)
  | word (s : Start) (m : Mode) (w : List Bool)

def Job.emit : Job → List Digit → List Digit
  | .scalar a,v => a.code++v
  | .word s m w,v => s.code++m.code w v

def Job.ticks : Job → Nat
  | .scalar a => a.ticks
  | .word _ m w => m.time 20 w

def Job.shift : Job → Int
  | .scalar _ => 0
  | .word _ m _ => m.distance

def Job.value : Job → Bool → Bool
  | .scalar a,c => a.value c
  | .word s m w,c => test s m w c

def Job.cost : Job → Nat
  | .scalar a => a.ticks
  | .word _ m w => 20+(10*w.length+5+m.suffix.length)

theorem Job.size (a : Job) (v : List Digit) : (a.emit v).length=a.cost+v.length := by
  cases a with
  | scalar b =>
    have e : b.code.length=b.ticks := by simpa [Script.ticks] using Script.size [b]
    rw [emit,List.length_append,cost,e]
  | word s m w => rw [emit,cost,List.length_append,start_length,size_code,Nat.add_assoc 20]

theorem Job.go {a : Job} (h : Port x j c (a.emit v)) :
    Port (run x a.ticks) (j+a.shift-↑a.ticks) (a.value c) v := by
  cases a with
  | scalar b =>
    have e : b.code.length=b.ticks := by simpa [Script.ticks] using Script.size [b]
    have f := h.follow (Script.job_finish c b)
    rw [e] at f
    rw [shift,Int.add_zero]
    exact f
  | word s m w => exact (execute h).2

theorem example_one (w : List Bool) (c : Bool) :
    test (.choose .clear .both) .third w c=true ↔ c=true ∧ number w=1 := by
  cases c <;> exact outer_test _ _

theorem example_two (w : List Bool) (c : Bool) :
    test .all .third w c=true ↔ number w=2 :=
  third_test w

end Rule30.LampStop.Borrow.Triple.Chain
