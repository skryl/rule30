import Rule30.DoubleRelayWireTaps

/-!
The same bank advances to every later X record. At each positive
record the physical sign written on tick eleven is the low digit
of the new Y at tick thirteen. Both the state and the next zero
test are determined by this digit.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire

def tick (n i : Nat) := 13*n+39*i
def write (n i : Nat) := tick n i+13
def port (m a i p : Nat) := site m (tail (a-i) p).length

variable {m a n p i : Nat} {q : Bool} {x : Row}

theorem At.many (h : At m x (bank a n p) q) :
    At m (run x (13*n)) (bank a 0 p) (Layout.flip q n) := by
  induction n generalizing q x with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,run_add,Clock.alternate]
    exact ih h.drain

theorem At.round (h : At m x (bank (a+1) 0 p) q) :
    At m (run x 39) (bank a 0 p) (!q) := by
  rw [show 39=13+13+13 by omega,run_add,run_add]
  exact h.enter.proceed.drain

theorem At.visit (h : At m x (bank a n p) q) (l : i≤a) :
    At m (run x (tick n i)) (bank (a-i) 0 p) (Layout.flip q (n+i)) := by
  induction i with
  | zero => exact h.many
  | succ i ih =>
    have r := ih (by omega)
    rw [show a-i=a-(i+1)+1 by omega] at r
    rw [show tick n (i+1)=tick n i+39 by unfold tick;omega,run_add,
      ←Nat.add_assoc,Clock.alternate,flipNot]
    exact r.round

theorem At.record (h : At m x (bank a n p) q) (l : i≤a) :
    At m (run x (write n i)) (tail (a-i) p) (Layout.flip q (n+i)) := by
  rw [write,run_add];exact (h.visit l).enter

theorem At.feedback (h : At m x (bank a n p) q) (l : i<a) :
    let b := run x (write n i+11) (port m a i p-7)
    let z := run x (write n i+13)
    b=Layout.flip q (n+i) ∧ z (port m a i p-9)=b ∧
      Wire.read m z 0=begin (a-i-1) b.toNat ∧
      Live m (begin (a-i-1) b.toNat) z ∧ testY z (port m a i p-9)=(!b) := by
  have u := h.record (Nat.le_of_lt l)
  have v : a-i=a-i-1+1 := by omega
  rw [v] at u
  have r := u.wire
  have e := u.proceed.zeroY
  rw [register] at e
  have f : site m (tail (a-i-1+1) p).length-9=site m (bank (a-i-1) 1 p).length := by
    rw [Wire.next,List.length_cons];unfold site Window.center;omega
  have g (c : Bool) : decide ((begin (a-i-1) c.toNat).y=0)=(!c) := by cases c <;> rfl
  have c : port m a i p=site m (tail (a-i-1+1) p).length := by rw [port];exact congrArg (fun t => site m (tail t p).length) v
  simp only [c,run_add]
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2,by rw [f,e,g,← r.1];rfl⟩

end Rule30.Two.Feedback.Five.Watch.Wire
