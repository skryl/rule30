import Rule30.WatchHeadCanalUnisonLimit

/-! Two fixed polarities on every address. Observe both moving
taps on one row. They are both low exactly on an empty launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Fast (Clock)
open Compass.Pulse (Word)

variable (q : Clock)

def Ready (k : Nat) := Tuned q (3*k) ∧ Tuned q (3*k+1)

theorem ready {n k : Nat} (h : 3*k+1<n) : Ready (finite q n) k :=
  ⟨tuned q (by omega),tuned q h⟩

theorem constant (k : Nat) : Ready (limit q) k :=
  ⟨every q _,every q _⟩

theorem baseline {k : Nat} (h : Ready q k) :
    q.row (2^(3*k)) (q.tap (3*k+1))=false ∧
    q.row (2^(3*k)) (q.tap (3*k+2))=false := by
  have a := h.1
  have b := h.2
  rw [Tuned,anchor,show 3*k/3=k by omega] at a
  rw [Tuned,anchor,show (3*k+1)/3=k by omega] at b
  exact ⟨a,b⟩

theorem shift (j : Nat) (b : Bool) (w : Word) :
    Queue.launch j (b::w)=2^j+2^(j+1)*(2+b.toNat+4*Queue.body w) := by
  rw [Queue.formula,Queue.body,Nat.pow_succ,Nat.mul_assoc,Nat.add_comm (2^j),←Nat.mul_succ]
  congr 1
  omega

theorem low (j : Nat) (w : Word) :
    Queue.launch j (false::w)=2^j+2^(j+2)*(1+2*Queue.body w) := by
  rw [Queue.formula,Queue.body,Nat.pow_add,Nat.mul_assoc,Nat.add_comm (2^j),←Nat.mul_succ]
  congr 1
  simp
  omega

theorem head {k : Nat} (h : Ready q k) (b : Bool) (w : Word) :
    q.row (Queue.launch (3*k) (b::w)) (q.tap (3*k+1))=b := by
  rw [shift,q.stride,(baseline q h).1,Bool.false_xor]
  cases b <;> simp <;> omega

theorem guardLow {k : Nat} (h : Ready q k) (w : Word) :
    q.row (Queue.launch (3*k) (false::w)) (q.tap (3*k+2))=true := by
  rw [low,q.stride,(baseline q h).2,Bool.false_xor,decide_eq_true (by omega)]

def signal (k t : Nat) :=
  q.row t (q.tap (3*k+1))=false ∧ q.row t (q.tap (3*k+2))=false

theorem exact {k : Nat} (h : Ready q k) (w : Word) :
    signal q k (Queue.launch (3*k) w) ↔ w=[] := by
  cases w with
  | nil => rw [Queue.vacant];exact iff_of_true (baseline q h) rfl
  | cons b w =>
    cases b
    · simp [signal,guardLow q h]
    simp [signal,head q h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
