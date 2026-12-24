import Rule30.QueueDialPinRoveScan

/-! End the scan by the eighth lap. Freeze on the selected side of that pair in moving coordinates, sample once for stopping and once more only if continuing. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def answerAt (h : Nat) (p : Int) (x : Row) : Option Bool :=
  if frame x (h*8) p then some (frame x (h*12) p) else none

def result (h z : Nat) (x : Row) (b : Option Bool) (next : Nat) :=
  ∃i,caught z x i ∧ i<16*h ∧ b=answerAt h (offset z i) x ∧ next=z+i/2

theorem readout (j : Nat) (v : Word) :
    answerAt (2^j) (line j v) (frame single (launch j v))=v.head? := by
  rw [answerAt,←Ruler.add,←Ruler.add]
  cases v with
  | nil => rw [(stopped j []).mpr rfl];rfl
  | cons b v =>
    have h : frame single (launch j (b::v)+2^j*8) (line j (b::v))=true := by
      cases e : frame single (launch j (b::v)+2^j*8) (line j (b::v))
      · exact False.elim (List.cons_ne_nil _ _ ((stopped ..).mp e))
      rfl
    rw [h,data];rfl

theorem sensed {j z : Nat} {v : Word} (h : 2*z≤target j v) (b : Option Bool) (next : Nat) :
    result (2^j) z (frame single (launch j v)) b next ↔
    b=v.head? ∧ next=target j v/2 := by
  have f := limit j v
  have a : line j v<0 := (base _).1
  have e : offset z (target j v-2*z)=line j v := by
    unfold target at *;unfold offset;omega
  have g : target j v-2*z<16*2^j := by omega
  have k : z+(target j v-2*z)/2=target j v/2 := by omega
  simp only [result,search h,exists_eq_left,e,readout,g,k,true_and]

def start (j t : Nat) := t+2^j*4

theorem real {j t z : Nat} {v w : Word} (h : 2*z≤target j v)
    (a : body w+t=focus j v) (b : Option Bool) (next : Nat) :
    result (2^j) z (frame (seed w) (start j t)) b next ↔
    b=sample (seed w) t j ∧ next=target j v/2 := by
  have e : frame (seed w) (start j t)=frame single (launch j v) := by
    rw [seed,←Ruler.add,start,←Nat.add_assoc,a,focus,←Nat.mul_add,launch]
  rw [e,sensed h,physical a]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
