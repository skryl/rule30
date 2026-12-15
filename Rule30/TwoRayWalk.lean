import Rule30.TwoRayTransfer
import Rule30.TransitFrontRegister

/-!
All finite two-counter tables on one unedited Rule 30 orbit, with
an external clock. After the physical selector outputs a bit, compare
the requested data one site at a time. A mismatch on bit i waits
exactly 2^i ticks without disturbing any earlier agreement. This
chooses the *first* matching checkpoint after the selector.
-/
namespace Rule30.Two.Ray
open Arithmetic Ruler Transit.Front
open Transit.Post (marker ray rays)
variable {m : Nat} {p : Table m} {c : State m} {t : Nat}

def sync (t : Nat) (w : Tape) (n : Nat) := find marker 1 ray 0 t w n

theorem lock (t : Nat) (w : Tape) (n : Nat) :
    sync t w n<2^n ∧ Agree n (raw (bank (t+sync t w n))) w := by
  have h := rays.finds 0 t n w
  simpa only [Agree,sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add,sync,raw,bank] using h

theorem first (t : Nat) (w : Tape) (n d : Nat)
    (e : Agree n (raw (bank (t+d))) w) : sync t w n≤d := by
  by_cases l : d<2^n
  · have a : Agree n (sample marker 1 ray 0 t d) w := by
      simpa only [Agree,sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add,raw,bank] using e
    exact Nat.le_of_eq (rays.unique l a)
  have := (lock t w n).1
  omega

/-- The observation clock uses neither source counter value. -/
def seek (p : Table m) (t : Nat) :=
  t+15+sync (t+15) (request p (bank t)) (span p (bank t) (t+2))

theorem progress (p : Table m) (t : Nat) : t+14<seek p t := by unfold seek;omega

theorem Holds.advance (h : Holds p c t) : Holds p (step p c) (seek p t) := by
  rw [seek,h.request,h.span]
  exact (lock _ _ _).2

theorem Holds.upper (h : Holds p c t) : seek p t<t+15+2^size (step p c) := by
  rw [seek,h.span]
  exact Nat.add_lt_add_left (lock _ _ _).1 _

theorem Holds.first (h : Holds p c t) {u : Nat}
    (l : t+14<u) (v : Holds p (step p c) u) : seek p t≤u := by
  rw [seek,h.request,h.span]
  have a := Ray.first (t+15) (code p (step p c)) (size (step p c)) (u-(t+15))
    (by rw [show t+15+(u-(t+15))=u by omega];exact v)
  omega

theorem Holds.signal (h : Holds p c t) :
    bank (t+14) 5=decide (count c (selects (p c.pc))=0) := by
  rw [bank,add]
  exact h.output

def boot (p : Table m) (c : State m) := sync 0 (code p c) (size c)

theorem init (p : Table m) (c : State m) : Holds p c (boot p c) := by
  have h := (lock 0 (code p c) (size c)).2
  rw [Nat.zero_add] at h
  exact h

def date (p : Table m) (c : State m) (n : Nat) :=
  iterateSource (seek p) (boot p c) n

theorem follows (h : Holds p c t) (n : Nat) :
    Holds p (iterateSource (step p) c n) (iterateSource (seek p) t n) := by
  induction n generalizing t c with
  | zero => exact h
  | succ n ih => exact ih h.advance

theorem trajectory (p : Table m) (c : State m) (n : Nat) :
    Holds p (iterateSource (step p) c n) (date p c n) :=
  follows (init p c) n

theorem correct (p : Table m) (c : State m) :
    Halts (step p) (stopped p) c ↔ ∃ n, bank (date p c n) (ray 6)=true := by
  unfold Halts
  exact exists_congr fun n => (trajectory p c n).halt.symm

/-- Essential limitation. At an unqualified time, the raw halt tap
will go high within 64 ticks even on an infinite nonhalting program. -/
theorem alias (t : Nat) : ∃ u, t≤u ∧ u≤t+64 ∧ bank u (ray 6)=true := by
  by_cases h : bank t (ray 6)=true
  · exact ⟨t,by omega,by omega,h⟩
  have e : bank (t+64) (ray 6)=(!bank t (ray 6)) := rays.flip 6 t
  exact ⟨t+64,by omega,by omega,e.trans (by rw [Bool.eq_false_iff.mpr h];rfl)⟩

end Rule30.Two.Ray
