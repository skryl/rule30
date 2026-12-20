import Rule30.GridRevisitVisitQuadPulseRelease

/-!
Transferring an arbitrarily long incoming count to a fresh field operation. A finite receiver can use the same raw bits for an infinite family of delays with no prediction of the operand, the marker, or which member arrives.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse
open Arithmetic (Agree iterate)
open Twin.Stage

def sequence (m : Nat) := Dispatch.idle 8 ++ stack (8192*m)
def program (m : Nat) (a : Tape) := Repeat.unscan (sequence m) a
def lane (w u : Nat) := 2^w*u

def Receiver (a : Tape) (h : Bool) (d w : Nat) (b : Bool) (s : Tape) :=
  ∀ {x : Tape} {n : Nat},2≤n → Future x n (edge h) → drop x n=a →
    Running (steps x d) (n+w) 0 b ∧ drop (steps x d) (n+w)=s

variable {x y a s : Tape} {n m r k w u d : Nat} {h b : Bool}

theorem seen (p : Running x n (count m) h) :
    Future (steps x (date m)) n (edge h) ∧
    drop (steps x (date m)) n=fillTrace (sequence m) (drop x n) := by
  unfold count at p
  have t := border p.delay
  have z : trace (steps x (12*(8192*m))) n (12*(8192*m))=stack (8192*m) :=
    p.pulses.split.1
  rw [show date m=12*(8192*m)+8 by unfold date;omega,steps_add]
  exact ⟨t.2,by rw [Repeat.before,t.1,Repeat.before x,z,sequence,fill_append]⟩

theorem full (p : Running x n (count m) h) (e : drop x n=program m a) :
    Future (steps x (date m)) n (edge h) ∧ drop (steps x (date m)) n=a := by
  obtain ⟨g,v⟩ := seen p
  rw [e,program,Repeat.packed] at v
  exact ⟨g,v⟩

theorem execute (q : Receiver a h d w b s) (hn : 2≤n)
    (p : Running x n (count m) h) (e : drop x n=program m a) :
    Running (steps x (date m+d)) (n+w) 0 b ∧ drop (steps x (date m+d)) (n+w)=s := by
  obtain ⟨g,v⟩ := full p e
  rw [steps_add];exact q hn g v

theorem same (e : Agree k x y) (d : Nat) : Agree k (steps x d) (steps y d) := by
  induction d with
  | zero => exact e
  | succ d ih => exact Rec.pushSame ih

theorem short (q : Receiver a h d w b s) (hn : 2≤n) (f : Future x n (edge h))
    (e : Agree (w+r) (drop x n) a) :
    Running (steps x d) (n+w) 0 b ∧ Agree r (drop (steps x d) (n+w)) s := by
  let y := Rec.concat x n a
  have eq : Agree (n+w+r) x y := by
    intro j l
    by_cases v : j<n
    · exact (if_pos v).symm
    rw [show y j=a (j-n) from if_neg v,←e _ (by omega),drop,Nat.add_sub_of_le (by omega)]
  have hf := Race.Guard.agree (y:=y) hn f (fun j l => eq _ (by omega))
  obtain ⟨u,g⟩ := q hn hf (Rec.tail x a n)
  have z := same eq d
  refine ⟨⟨rfl,⟨Race.Guard.agree (by omega : 2≤n+w) u.mark.future
    (fun j l => (z _ (by omega)).symm)⟩⟩,?_⟩
  rw [←g]
  exact fun j l => z _ (by omega)

private theorem train (s : Tape) (i : Nat) :
    fillTrace (stack i) s=iterate (fillTrace history) i s := by
  induction i with
  | zero => rfl
  | succ i ih => rw [show stack (i+1)=history++stack i from rfl,fill_append,ih];rfl

theorem timed (p : Running x n (count (m+lane k u)) h)
    (e : Agree k (drop x n) (program m a)) :
    Future (steps x (date (m+lane k u))) n (edge h) ∧
    Agree k (drop (steps x (date (m+lane k u))) n) a := by
  obtain ⟨g,f⟩ := seen p
  have l : 8192*(m+lane k u)=2^k*(8192*u)+8192*m := by
    rw [Nat.mul_add,Nat.add_comm,lane,Nat.mul_left_comm]
  have z := (law history).repeats k (8192*u) (drop x n)
  have b : Agree k (iterate (fillTrace history) (2^k*(8192*u)) (drop x n))
      (program m a) := fun j l => (z _ l).trans (e _ l)
  have q := (law (sequence m)).preserve b
  rw [program,Repeat.packed] at q
  rw [f,sequence,fill_append,train,l,Arithmetic.iterate_add]
  rw [sequence,fill_append,train] at q
  exact ⟨g,q⟩

theorem periodic (q : Receiver a h d w b s) (hn : 2≤n)
    (p : Running x n (count (m+lane (w+r) u)) h)
    (e : Agree (w+r) (drop x n) (program m a)) :
    Running (steps x (date (m+lane (w+r) u)+d)) (n+w) 0 b ∧
    Agree r (drop (steps x (date (m+lane (w+r) u)+d)) (n+w)) s := by
  obtain ⟨g,v⟩ := timed p e
  rw [steps_add];exact short q hn g v

theorem andGate (h b : Bool) (s : Tape) :
    Receiver (Route.board b s) h 142 190 (h && b) s := by
  intro x n;exact Route.release

end Quad.Pulse

end Rule30.Grid.Revisit.Visit
