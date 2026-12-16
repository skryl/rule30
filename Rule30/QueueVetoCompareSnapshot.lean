import Rule30.QueueVetoCompareResult

namespace Rule30.QueueVeto.Compare.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare.Focus.Path (state live successor)
open Queue.Binary (State parse)
open Pulse (Word)
open Bobbin (program rate speed)
open Watched (alarm)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A simulation for any matched input with proved exhaustion
semantics and report timing. No time limit applies to the live path. -/

structure Witness (b : Board) (w : Word) : Prop extends b.Matches w where
  sound : ∀ i, CTS.halted (current w i) → b.good=true
  deadline : b.good=true → ∃ i, live program w i ∧ CTS.halted (current w i) ∧ commandAt w i<b.due

/-- Include physical initialization in the first transition. -/
def startAt (w : Word) (i : Nat) := if i=0 then 0 else commandAt w i

def Snapshot (b : Board) (w : Word) (i : Nat) (z : Row) :=
  let c := b.clock w
  let t := stamp w i
  let d := commandAt w i
  State c (current w i) t ∧
    (∀ j v, parse c (Queue.Fast.raw program).length (c.row t) j v=true ↔
        i=j ∧ v=(current w i).tape) ∧
    ∀ p, run z (d-startAt w i) (b.point d p)=c.row t p

variable {b : Board} {w : Word} {i : Nat}

theorem started (w : Word) (i : Nat) : startAt w i≤commandAt w i := by
  unfold startAt;split <;> omega

theorem snapshot (b : Board) (h : live program w i) :
    b.Snapshot w i (run b.row (startAt w i)) := by
  obtain ⟨e,f,g⟩ := Queue.Binary.reaches (b.initialAge w) h
  refine ⟨⟨i,e,f,g⟩,Queue.Binary.parsed _ f g,?_⟩
  intro p
  rw [←run_add,Nat.add_sub_of_le (started w i)]
  exact b.moving w i p

theorem orderedAt (b : Board) {j : Nat} (h : live program w j) (l : i<j) :
    commandAt w i<commandAt w j :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left
    (Queue.Binary.earlier (b.table w) (b.initialAge w) h l) _) speed

end Rule30.QueueVeto.Compare.Board
