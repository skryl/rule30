import Rule30.LampStopCarrier29Low
import Rule30.LampStopCarrier29High
import Rule30.LampStopCarrier29Idle

/-! The residue passes through any finite stack and the count is never erased. -/
namespace Rule30.LampStop.Carrier29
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

variable {x : Row} {n m t : Nat} {b : Bool} {v w : List Bool} {u : Trace}

theorem panel {cs : List Field.Pair.Prime.Cut}
    (h : 2≤n) (a : Shows x n pulse) (s : Slot x n b 0) (l : m≤715)
    (e : Field.Pair.Prime.parts pulse u cs m (start b)=true) :
    Shows x (n+m) u := by
  let r := 12+2*u.length
  have f := Lane.view x r
  have i := (f.history h (u:=pulse) (by unfold r;rw [show pulse.length=4 by rfl];omega)).mpr a
  have o := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,s j (by omega)]
    rfl) e
  rw [Nat.add_assoc] at o
  exact (f.history (by omega) (by unfold r;omega)).mp o.future

theorem transmit (h : 2≤n) (a : Shows x n pulse) (s : Slot x n b 0) :
    Shows x (n+715) (report b) := by
  cases b
  · exact panel h a s (by decide) checkLow
  exact panel h a s (by decide) checkHigh

theorem waiting_length (b : Bool) : (waiting b).length=charge b := by
  simp [waiting]

theorem visible (h : Shows x n (report b)) {r : Nat} (l : r<charge b) :
    trit x n r=clock (5+r) := by
  have f := h r (by rw [report,List.length_append,waiting_length]; omega)
  unfold report at f
  rw [List.getElem_append_left (by rw [waiting_length];exact l)] at f
  unfold waiting at f
  rw [
    List.getElem_map,List.getElem_range] at f
  exact f

theorem launched (h : Shows x n (report b)) :
    Shows (frame x (charge b)) n pulse := by
  intro t l
  have f := h (charge b+t) (by rw [report,List.length_append,waiting_length];omega)
  unfold report at f
  rw [List.getElem_append_right (by rw [waiting_length];omega),
    Quad.Pulse.Beat.Toggle.trit,Ruler.add] at f
  simp only [waiting_length,Nat.add_sub_cancel_left] at f
  exact f

theorem next (h : 2≤n) (a : Shows x n pulse) (p : Packed x n 0 (b::w)) :
    Shows (frame x (charge b)) (n+715) pulse ∧
    Packed (frame x (charge b)) (n+715) 0 w := by
  obtain ⟨s,g⟩ := p
  have z := transmit h a s
  exact ⟨launched z,period (quiet g (fun _ l => visible z l)) (by cases b <;> decide)⟩

def cost (w : List Bool) := 488*w.length+29*w.count true

theorem cons (b : Bool) (w : List Bool) : cost (b::w)=charge b+cost w := by
  cases b <;> simp [cost,charge,List.count_cons] <;> omega

theorem execute (h : 2≤n) (a : Shows x n pulse) (p : Packed x n 0 (v++w)) :
    Shows (frame x (cost v)) (n+715*v.length) pulse ∧
    Packed (frame x (cost v)) (n+715*v.length) 0 w := by
  induction v generalizing x n with
  | nil => simpa [cost,Ruler.origin] using And.intro a p
  | cons b v ih =>
    rw [List.cons_append] at p
    obtain ⟨i,j⟩ := next h a p
    rw [cons,Ruler.add,List.length_cons,show n+715*(v.length+1)=n+715+715*v.length by omega]
    exact ih (by omega) i j

end Rule30.LampStop.Carrier29
