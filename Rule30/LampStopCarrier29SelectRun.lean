import Rule30.LampStopCarrier29SelectWord
import Rule30.LampStopCarrier29SelectTest
import Rule30.LampStopCarrier29SelectSwap

/-! A saturated three-state operation and a one-test. Their output is the physical input to the next command. -/
namespace Rule30.LampStop.Carrier29.Rearm.Select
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

theorem left_ok (i : Fin 3) : ∃cs,
    Field.Pair.Prime.parts (raw i) (lead++transition i) cs 129 head=true :=
  ⟨_,begin_check i⟩

theorem right_ok (d : Bool) (i : Fin 3) : ∃cs,
    Field.Pair.Prime.parts (transition i) (pause d++signal (read d i.val)) cs
      (rest d) (tail d)=true := by
  cases d
  · exact ⟨_,checkTest i⟩
  exact ⟨_,checkSwap i⟩

theorem lookup (d : Bool) (k : Nat) : read d (key k).val=read d k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | i+2 =>
    rw [show (key (i+2)).val=2 by unfold key;simp]
    rfl

theorem step {x : Row} {n k : Nat} {s : Tape} {d : Bool} (h : Machine x n k (slot d s)) :
    Machine (frame x (87+delay d)) (n+(129+rest d)) (read d k) s := by
  have l := h.space
  obtain ⟨a,b⟩ := section_run l (extract h.live) h.west (left_ok (key k))
  obtain ⟨u,v⟩ := section_run (by omega) a b (right_ok d _)
  have j := And.intro (finish u) v
  rw [←Ruler.add,Nat.add_assoc,show lead.length=87 by simp [lead,carrier],
      show (pause d).length=delay d by simp [pause,carrier],lookup] at j
  exact ⟨by omega,j.1,j.2⟩

def gate (swap : Bool) : Word where
  size := 129+rest swap
  time := 87+delay swap
  action := read swap
  install := slot swap
  run := step

theorem swap_twice (k : Nat) :
    (join (gate true) (gate true)).action k=min 2 k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | i+2 =>
    rw [Nat.min_eq_left (by omega : 2≤i+2)]
    rfl

theorem one (k : Nat) : (gate false).action k=(decide (k=1)).toNat := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | i+2 =>
    rw [decide_eq_false (by omega)]
    rfl

end Rule30.LampStop.Carrier29.Rearm.Select
