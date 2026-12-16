import Rule30.FlareBobbinMatchSignal
import Rule30.ForwardLoomBobbinNonregular

/-! Physical two-packet retry, exact fixed alarm and calibrated moving reader agree for independent unbounded Bobbin depth operands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open ForwardLoom.Bobbin.Machine (Wire)
open Pulse (Word)
open Center.Reverse (word)
open Center (word_bit)
open Fast (Clock Top)
open Port (Rest)
open Resend (opened)
open Resend.Train (packet)
set_option Elab.async false
variable {i j k t r n : Nat} {x : Row} {a : Int} {w : Word} {u v : Bool}

theorem aligned (i j : Nat) : (lengths (input i j)).1=(lengths (input i j)).2 ↔ i=j := by
  rw [input,count]
  exact different

theorem wire (i j : Nat) :
    Wire ForwardLoom.Bobbin.source code (front (input i j)) (input i j) :=
  wireOf ((outcome i j).trans (aligned i j).symm)

theorem alarm (i j : Nat) :
    Column.detects (code.row (input i j)) ↔ i=j := (fixed _).trans (aligned ..)

theorem timing (i : Nat) :
    Column.initialPair (code.row (input i i)) (126+286*(operand i).length) ∧
    Column.Heartbeat.breaks (code.row (input i i)) (127+286*(operand i).length) := by
  have p := exactAlarm ((aligned i i).mpr rfl)
  rw [input,count] at p
  exact p

theorem result (i j : Nat) :
    let w := input i j
    let x := code.row w
    let H := Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source w)
    x=(clock w).x ∧ (H ↔ i=j) ∧ (H ↔ stopped (clock w)) ∧
      (H ↔ Column.detects x) ∧ (H ↔ Prefix.alarm.eventually x) ∧
      (H → ForwardLoom.Bobbin.Machine.retry x (front w)) ∧
      (¬H → Rounds.Protected (run x 9) (front w+1) 10 ∧ Column.Heartbeat.intact x) := by
  let a := wire i j
  refine ⟨place _,outcome i j,moving _,a.correct,a.spatial,a.send,?_⟩
  intro h
  exact ⟨(apart (fun e => h ((outcome i j).mpr ((aligned i j).mp e)))).1,a.quiet.mp h⟩

/-- This statement concerns reading the raw source tape, before the
two operands are put on parallel physical tracks. -/
theorem nonregular (n : Nat) (step : Fin n → Bool → Fin n) (q : Fin n)
    (accept : Fin n → Prop) :
    ¬∀ i j,accept ((input i j).foldl step q) ↔ Column.detects (code.row (input i j)) := by
  intro h
  have p := ForwardLoom.Bobbin.Fifo.Depth.separate step q accept
    (fun i => ForwardLoom.Bobbin.Fifo.Depth.blocks (operand i))
    (fun j => gap ++ ForwardLoom.Bobbin.Fifo.Depth.blocks (operand j))
    (fun i j => (h i j).trans (alarm i j))
  exact ForwardLoom.Bobbin.Fifo.Depth.infinite n _ p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Match
