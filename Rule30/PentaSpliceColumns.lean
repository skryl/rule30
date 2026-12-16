import Rule30.PentaSpliceMemory

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

open Diagonal.Packets
open Diagonal.Packets.Ground (right)
variable {z : Tape} {r : Nat}

theorem Tape.repeats.shift (h : z.repeats 0 r) (d : Bool) (j : Int) (l : j< -92*↑r) :
    right (z.begin d) (65*r) j=z.begin d (j+92*↑r) := by
  have a := h.returned d j (by omega)
  simpa [right,run] using a

/-- Unique finite extension of one period of instructions.  The
recurrence uses a fixed initial phase to generate the western field.
The resulting field is valid for either phase. -/
theorem Tape.repeats.extend (h : z.repeats 0 r) (x : Row) (m : Nat)
    (base : ∀j : Int,-92*↑r≤j → x j=z.begin false j)
    (loop : ∀j : Int,-↑m≤j → j< -92*↑r →
      right x (65*r) j=x (j+92*↑r))
    (j : Int) (l : -↑m≤j) : x j=z.begin false j := by
  have a := h.1
  induction m generalizing x j with
  | zero => exact base _ (by omega)
  | succ m ih =>
    have prev (i : Int) (u : -↑m≤i) : x i=z.begin false i :=
      ih x base (fun k v w => loop k (by omega) w) i u
    by_cases e : -92*↑r≤j
    · exact base j e
    apply Spatial.cancel (t:=65*r) (fun k v _ => prev _ (by omega))
    rw [loop j l (by omega),h.shift false j (by omega),prev _ (by omega)]

end Rule30.Penta.Splice
