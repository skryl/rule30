import Rule30.BobbinLogicTailResonanceQuotientClock

/-! A local test for direct reuse. It accepts arbitrary steering words,
without requiring the large finite-tree encoder to reproduce itself.
The controller receives a one-place phase perturbation on the high arm.
All other history coordinates are determined by the coefficient and
the choice of entrance clock. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock
open Action (rep)
open Drift (Sends)
open Subst
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def phases (b : Bool) (m : Coefficient) := inlet b++track b++route b m
def reply (b : Bool) (m : Coefficient) := Quotient.path b++track b++route b m
def receive (p : Digit) (b : Bool) (m : Coefficient) :=
  p::((Quotient.path b++track b)++(route b m).dropLast)

theorem span (p : Digit) (b : Bool) (m : Coefficient) :
    (receive p b m).length=87 := by
  have h := congrArg List.length (ends b m)
  have t := time b m
  have d : (Quotient.path b++track b).length=duration b := by cases b <;> rfl
  simp only [receive,List.length_cons,List.length_append,List.length_singleton,List.length_nil] at h ⊢
  rw [List.length_append] at d
  omega

theorem loop (p : Digit) (b : Bool) (m : Coefficient) :
    p::reply b m=receive p b m++[0] := by
  rw [reply,receive,List.cons_append,List.append_assoc (Quotient.path b++track b),ends]

theorem group (b : Bool) (m : Coefficient) :
    Sends (phases b m) (rep unit 5) (phases b m) (image m) :=
  ((five b).thenRun (transform b)).thenRun (feed b m)

theorem bit (b : Bool) (m : Coefficient) :
    Sends (phases b m) (rep unit (Ramp.label b)) (reply b m) [] :=
  ((digit b).thenRun (Sends.empty (track b))).thenRun (Sends.empty (route b m))

theorem passage (b : Bool) (m : Coefficient) (n : Nat) :
    Sends (phases b m) (rep unit (count n b)) (reply b m) (rep (image m) n) := by
  rw [count,rep.add,rep.mul]
  simpa only [List.append_nil] using Sends.join (Fifo.Scale.copies (group b m) n) (bit b m)

def Renew (c : Tape) (b : Bool) (m : Coefficient) (d : Nat) (t : Tape)
    (p : Digit := 0) :=
  ∃v, Sends (receive p b m) c (phases b m) v ∧ send 0 v=send 0 (next t d)

theorem reusable {c t : Tape} {b : Bool} {m : Coefficient} {d : Nat} {p : Digit}
    (h : Renew c b m d t p) (n : Nat) :
    turns (turn (entry p c (count n b))) 87 = turn (entry 0 t (d+factor m*n)) := by
  obtain ⟨v,y,z⟩ := h
  have a := y.join (passage b m n)
  have k := Fifo.Scale.closes (p:=p) (q:=0) (i:=receive p b m)
    (a:=c++rep unit (count n b)) (by rw [a.1,loop])
  rw [a.2,span] at k
  rw [shifted,entry,k]
  change send 0 (v++rep (image m) n)=send 0 (t++rep unit (d+factor m*n))
  rw [rep.add,←List.append_assoc,send.append,z,equal,send.append 0 (t++rep unit d)]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock
