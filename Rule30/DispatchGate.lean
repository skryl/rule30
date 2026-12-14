import Rule30.DispatchSupply

/-!
Both phases return to the same moving boundary. Replacing either
or both options at the write tick still preserves the entire unread
suffix. No replacement is required on the executing trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Dispatch
open Ruler

set_option maxRecDepth 18000
set_option maxHeartbeats 50000000

theorem parity0 (n : Nat) : second (2*n)=false := by
  simp [second]

theorem parity1 (n : Nat) : second (2*n+1)=true := by
  unfold second
  exact decide_eq_true (by omega)

theorem firstData (p : Plan) (n : Nat) : datum p (2*n)=(p n).1 := by
  rw [datum,parity0,if_neg (by decide),show 2*n/2=n by omega]

theorem nextData (p : Plan) (n : Nat) : datum p (2*n+1)=(p n).2 := by
  rw [datum,parity1,if_pos rfl,show (2*n+1)/2=n by omega]

private theorem loadBits (s d : Bool) :
    LowEq (evolve (pack (true,s) false d) 1170) (head (loaded s d)) (span (loaded s d)) ∧
    (pack (true,s) false d).testBit 1471=d := by
  cases s <;> cases d <;> decide +kernel

private theorem chooseBits (s d b g : Bool) :
    LowEq (evolve (changed s d b g) 1109)
      (head (true,select s g b)) (span (true,select s g b)) := by
  cases s <;> cases d <;> cases b <;> cases g <;> decide +kernel

variable {s d g : Bool} {p : Plan} {n k : Nat} {y : Row} {q : State}

private theorem output (h : Mark (group q) (span q) k y (-3934))
    (e : LowEq k (head q) (span q)) : Face q (shift y (-1477)) := by
  refine ⟨fun i hi => ?_,?_⟩
  · rw [shift,show (-2457:Int)+↑i+ -1477= -3934+i by omega,h.1 _ hi,e.read _ hi]
  obtain ⟨j,lt,a⟩ := h.2
  refine ⟨j,lt,fun i hi => ?_⟩
  rw [shift,show (-2457:Int)+↑(span q)+i+ -1477= -3934+↑(span q)+i by omega,a _ hi]

def advance (y : Row) := shift (frame y 1170) (-1477)

theorem Active.load (h : Active p (2*n) (true,s) y) (proof : LoadOk s (p n).1) :
    y (-2463)=(p n).1 ∧ Active p (2*n+1) (loaded s (p n).1) (advance y) := by
  have a := h.entry
  rw [parity0,firstData] at a
  obtain ⟨last,cols⟩ := proof _ _ a
  obtain ⟨low,raw⟩ := loadBits s (p n).1
  refine ⟨(a.1 1471 (by omega)).trans raw,?_⟩
  have tr : Trace (second (2*n)) (frame y) := by
    rw [parity0];exact Trace.ordinary cols
  exact tr.finish (by rw [origin];exact h) (output last low)

theorem Active.written (h : Active p (2*n+1) (loaded s (p n).1) y) :
    Written s (p n).1 (p n).2 y := by
  have a := h.entry
  rw [parity1,nextData] at a
  exact a.contact.1

theorem Active.choose (h : Active p (2*n+1) (loaded s (p n).1) y)
    (b g : Bool) (proof : ChooseOk s (p n).1 b g) :
    Active p (2*(n+1)) (true,select s g b)
      (shift (frame (edited (frame y 61) b g) 1109) (-1477)) := by
  have a := h.entry
  rw [parity1,nextData] at a
  obtain ⟨_,cols,m⟩ := a.contact
  obtain ⟨out,k⟩ := proof _ _ (revised m b g)
  have tr : Trace (second (2*n+1)) (compareRun y b g) := by
    rw [parity1];exact Trace.compare cols k
  have st : compareRun y b g 0=y := by rw [compareRun,if_pos (by decide),origin]
  have last : compareRun y b g 1170=frame (edited (frame y 61) b g) 1109 := by
    rw [compareRun,if_neg (by decide)]
  rw [show 2*(n+1)=2*n+1+1 by omega,← last]
  apply tr.finish (s:=loaded s (p n).1) (by rw [st];exact h)
  rw [last]
  exact output out (chooseBits _ _ _ _)

theorem Active.natural (h : Active p (2*n+1) (loaded s (p n).1) y)
    (proof : ∀ b g, ChooseOk s (p n).1 b g) :
    Active p (2*(n+1)) (true,select s (p n).2 (p n).1) (advance y) := by
  have a := h.choose (s || (p n).1) (p n).2 (proof _ _)
  rw [h.written.same,← add,show select s (p n).2 (s || (p n).1)=
       select s (p n).2 (p n).1 by cases s <;> rfl] at a
  exact a

end Rule30.Rotor.Front.Pair.Dispatch
