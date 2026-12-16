import Rule30.TrackChimeOctetCycle

/-! Each even block receives at most one value. Each odd block
contributes a logical low, independently of the eastern continuation. -/
namespace Rule30.TrackChime.Octet
open Beat (Kind Pin kind)
open Trio (State)
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1800000

def observed (x : Row) (n : Nat) :=
  if idle (2*n) then false else Trio.choose (reg x (2*n)) (bit x (2*n)) (bit x (2*n+1))

def repeated (x : Row) (u : Nat → Bool) :=
  (∀n,n%2=1 → u n=false) ∧ ∀n j,j<2 → asked x (2*n+j) → bit x (2*n+j)=u n

def agrees (x : Row) (u : Nat → Bool) :=
  ∀n,Trio.high (kind (Trio.date 0 n)) (reg x (2*n))≠reg x (2*n) → observed x n=u n

variable {x : Row} {u : Nat → Bool} {m n : Nat}

theorem within (n j : Nat) (l : j<2) :
    mode (2*n+j)=kind (Trio.date 0 n) ∧ focus (2*n+j)=Trio.pin (kind (Trio.date 0 n)) j :=
  Trio.within 0 n j l

theorem first (n : Nat) :
    mode (2*n)=kind (Trio.date 0 n) ∧ focus (2*n)=Trio.pin (kind (Trio.date 0 n)) 0 :=
  within n 0 (by decide)

theorem odd (n : Nat) : idle (2*n)=true ↔ n%2=1 := by
  rw [idle,decide_eq_true_iff,show 2*n/2=n by omega]

theorem sameHalf (n : Nat) : idle (2*n+1)=idle (2*n) := by
  rw [idle,idle,show (2*n+1)/2=2*n/2 by omega]

theorem one (h : Kind) (s : State) (d a b : Bool) :
    touch h (Trio.pin h 1) d (touch h (Trio.pin h 0) d s a) b =
      Trio.latch h s (if d then false else Trio.choose s a b) := by
  decide +revert +kernel

theorem block (x : Row) (n : Nat) :
    reg x (2*(n+1))=Trio.latch (kind (Trio.date 0 n)) (reg x (2*n)) (observed x n) := by
  rw [Nat.mul_succ,reg,reg,(first n).1,(first n).2,(within n 1 (by decide)).1,
    (within n 1 (by decide)).2,sameHalf]
  exact one _ _ _ _ _

theorem feed (h : Kind) (s : State) (d a b v : Bool) (l : d=true → v=false)
    (f : d=false ∧ s=Trio.pin h 0 → a=v)
    (k : d=false ∧ touch h (Trio.pin h 0) d s a=Trio.pin h 1 → b=v)
    (e : Trio.high h s≠s) :
    (if d then false else Trio.choose s a b)=v := by decide +revert +kernel

theorem enough (g : Armed x) (r : repeated x u) : agrees x u := by
  intro n e
  have h (j : Nat) (l : j<2) : idle (2*n+j)=false ∧ reg x (2*n+j)=focus (2*n+j) →
      bit x (2*n+j)=u n := by
    rw [←requested g]
    exact r.2 n j l
  have a := h 0 (by decide)
  rw [Nat.add_zero,(first n).2] at a
  have b := h 1 (by decide)
  rw [reg,(first n).1,(first n).2,(within n 1 (by decide)).2,sameHalf] at b
  exact feed _ _ _ _ _ _ (fun p => r.1 n ((odd n).mp p)) a b e

theorem commute (a : agrees x u) (n : Nat) : reg x (2*n)=Trio.scan u 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,Trio.scan,←ih]
    by_cases e : Trio.high (kind (Trio.date 0 n)) (reg x (2*n))=reg x (2*n)
    · simp [Trio.latch,e]
    rw [a n e]

theorem closed (h : Kind) (r : Pin) (d b : Bool) : touch h r d 3 b=3 := by
  rw [touch,Trio.closed]
  split <;> rfl

theorem holds (e : reg x m=3) (l : m≤n) : reg x n=3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact e
  | succ k ih => rw [←Nat.add_assoc,reg,ih (by omega),closed]

end Rule30.TrackChime.Octet
