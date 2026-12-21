import Rule30.LampStopCarrier29RimQuarterDuetCause

/-! The frontier of the raw pair has an eight-tick common history, then its western bit discriminates an exhausted loop or the branch selected at the marker. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

def send (p : Nat) : Trace → Trace
  | [] => []
  | q::v => Growth.triple (p.testBit 9) (p.testBit 10) :: send (tick q p) v

theorem length_send (p : Nat) (v : Trace) : (send p v).length=v.length := by
  induction v generalizing p with
  | nil => rfl
  | cons q v ih => rw [send,List.length_cons,ih,List.length_cons]

variable {x : Row} {n k p : Nat} {v w : Trace} {s : State}

theorem traffic (d : Data x n p) (h : Shows x n v) : Shows x (n+11) (send p v) := by
  induction v generalizing x p with
  | nil => intro i l;simp [send] at l
  | cons q v ih =>
    have a : Shows (frame x 1) n v := by
      intro i l
      have z := h (i+1) (by simp;omega)
      rw [List.getElem_cons_succ] at z
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact z
    rw [send]
    intro i l
    cases i with
    | zero =>
      rw [List.getElem_cons_zero,Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
        show (1-↑(n+11:Nat):Int)= -↑(n+10:Nat) by omega,
        show (2-↑(n+11:Nat):Int)= -↑(n+9:Nat) by omega,d 10 (by decide),d 9 (by decide)]
    | succ i =>
      have z := ih (d.next (h 0 (by simp))) a i (by simp at l ⊢;omega)
      rw [List.getElem_cons_succ]
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm] at z
      exact z

theorem concat (a : Shows x n v) (b : Shows (frame x v.length) n w) :
    Shows x n (v++w) := by
  intro i l
  by_cases h : i<v.length
  · rw [List.getElem_append_left h]
    exact a _ h
  rw [List.getElem_append_right (by omega)]
  have e := b (i-v.length) (by simp at l;omega)
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_sub_of_le (by omega)] at e
  exact e

namespace Sensor

/-- False mode tests exhaustion, true mode tests the next low digit at exhaustion. -/
def state (q : Bool) : State := ⟨true,if q then 2 else 1⟩
def common (q : Bool) : Trace := if q then Pick.digits "21212122" else Pick.digits "12201212"
def gate (b e live : Bool) := if live then Threshold.untouched else marker b e
def answer (q e live : Bool) := if q then e else !live

def Accept (q live : Bool) := q=true → live=false
instance (q live : Bool) : Decidable (Accept q live) := by
  unfold Accept
  infer_instance

theorem checked (q b e live : Bool) (a : Accept q live) :
    let w := (gate b e live).take 8
    w.length=8 ∧ send (word 136 (state q)) w=common q ∧
      (evolve (word 136 (state q)) w).testBit 10=(!answer q e live) := by
  revert q b e live
  decide +kernel

theorem reads {q b e live : Bool} (a : Accept q live)
    (h : At x n 136 (state q)) (r : Shows x n (gate b e live)) :
    Shows x (n+11) (common q) ∧
    frame x 8 (-↑(n+10:Nat))=(!answer q e live) := by
  have c := checked q b e live a
  have g : Shows x n ((gate b e live).take 8) := by
    intro i l
    rw [List.getElem_take]
    exact r i _
  have f := traffic h g
  rw [c.2.1] at f
  have z := Data.run h g
  rw [c.1] at z
  exact ⟨f,(z 10 (by decide)).trans c.2.2⟩

end Sensor

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
