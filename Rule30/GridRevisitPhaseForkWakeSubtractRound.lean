import Rule30.LampStopBorrowTripleWeave
import Rule30.Cascade

/-!
A diagonal supply for a repeating program. For a finite nonempty
program header b and a staggered interface s, the next input must
be b followed by the routed copy of the entire input. A finite
queue and the current interface generate exactly this fixed point.
The queue is an initialization algorithm. It does not drive Rule 30
during the run and does not use any control values.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
open LampStop.Borrow.Triple
open Diagonal (Digit Tape)
set_option maxHeartbeats 2400000

structure Stock where
  body : List Digit
  lanes : List Digit

namespace Stock
variable (s : Stock)

def out := s.body.headD (false,false)
def next : Stock := match s.body with
  | [] => s
  | d::w => let a := pull s.lanes d
            ⟨w++[a],advance a s.lanes⟩
def state : Nat → Stock
  | 0 => s
  | t+1 => (state t).next
def stream : Tape := fun t => (s.state t).out

theorem advance_length (u : Digit) (v : List Digit) : (advance u v).length=v.length := by
  induction v generalizing u with
  | nil => rfl
  | cons d v ih => rw [advance,List.length_cons,ih,List.length_cons]

@[simp] theorem length : s.next.body.length=s.body.length := by
  rcases s with ⟨_|⟨d,w⟩,h⟩ <;> simp [next]

@[simp] theorem depth : s.next.lanes.length=s.lanes.length := by
  rcases s with ⟨_|⟨d,w⟩,h⟩ <;> simp [next,advance_length]

theorem move (t : Nat) : s.state (t+1)=s.next.state t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg next ih

theorem shifted (t : Nat) : s.stream (t+1)=s.next.stream t :=
  congrArg out (s.move t)

theorem beginning (t : Nat) (l : t<s.body.length) : s.stream t=s.body[t] := by
  induction t generalizing s with
  | zero =>
    rcases s with ⟨_|⟨d,w⟩,h⟩
    · simp at l
    rfl
  | succ t ih =>
    rw [shifted,ih _ (by rw [length];omega)]
    rcases s with ⟨_|⟨d,w⟩,h⟩
    · simp at l
    simp only [List.length_cons] at l
    simp only [next,List.getElem_append_left (show t<w.length by omega),List.getElem_cons_succ]

theorem fixed (l : 0<s.body.length) (t : Nat) :
    s.stream (s.body.length+t)=weave s.lanes s.stream t := by
  induction t generalizing s with
  | zero =>
    rw [Nat.add_zero,weave_zero]
    rcases s with ⟨_|⟨d,w⟩,h⟩
    · simp at l
    rw [List.length_cons,shifted,beginning _ _ (by rw [length];simp)]
    simp only [next,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
    rfl
  | succ t ih =>
    have z := ih s.next (by rw [length];exact l)
    rw [length,←shifted] at z
    have r : rest s.stream=s.next.stream := funext s.shifted
    have e : s.next.lanes=advance (pull s.lanes (s.stream 0)) s.lanes := by
      rcases s with ⟨_|⟨d,w⟩,h⟩
      · simp at l
      rfl
    rw [←Nat.add_assoc,z,e,←r,←weave_rest]
    rfl

theorem supplied (l : 0<s.body.length) (t : Nat) :
    pack s.stream (s.body.length+t)=s.body++route s.lanes (pack s.stream t) := by
  rw [←weave_prefix]
  apply List.ext_getElem
  · simp
  intro i a b
  rw [pack_get]
  by_cases h : i<s.body.length
  · rw [List.getElem_append_left h,s.beginning i h]
  rw [List.getElem_append_right (by omega),pack_get,
    ←s.fixed l,Nat.add_sub_of_le (by omega)]

end Stock
end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
