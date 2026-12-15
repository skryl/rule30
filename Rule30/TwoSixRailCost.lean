import Rule30.TwoSixRailLimit

/-!
Cost of recovering J invariant bits. The initial six-bit correction
costs less than 64 ticks. Each bit then tests at most two doublings
and moves to a later reference phase. Even the provisional period
tests look less than 64*4^J ticks ahead, independently of the age
of the observed row. This is a bound on simulated phase, not CPU cost.
-/
namespace Rule30.Two.Six.Rail
open Rotor.Front.Pair.Compass.Bell.Port (Lane)
open Ruler (frame)

def correction (c : Lane) := if c.x (c.a-1) then c.p else 0

def delta (c : Lane) :=
  if c.grows then correction c + (if c.lower.grows then correction c.lower else 0) else 0

def cursor (c : Lane) : Nat → Lane
  | 0 => c
  | n+1 => (cursor c n).next

def elapsed (c : Lane) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed c n+delta (cursor c n)

theorem lower (c : Lane) : c.lower.x=frame c.x (correction c) := by
  simp only [Lane.lower,Lane.view,correction]
  split
  · rfl
  exact (Ruler.origin c.x).symm

theorem move (c : Lane) : c.next.x=frame c.x (delta c) := by
  change c.find.x=_
  rw [Lane.find,delta]
  split
  · split
    · rw [lower,lower,←Ruler.add]
    rw [Nat.add_zero,lower]
  exact (Ruler.origin c.x).symm

theorem limit (c : Lane) : delta c+c.p≤c.next.p ∧ c.next.p≤4*c.p := by
  have a : correction c≤c.p := by unfold correction;split <;> omega
  have b : correction c.lower≤c.p+c.p := by
    unfold correction;split
    · exact Nat.le_refl _
    omega
  change delta c+c.p≤c.find.p ∧ c.find.p≤4*c.p
  rw [Lane.find,delta]
  split
  · split <;> simp only [Lane.lower,Lane.drop,Lane.view] at * <;> omega
  omega

theorem at_phase (c : Lane) (n : Nat) :
    (cursor c n).x=frame c.x (elapsed c n) := by
  induction n with
  | zero => exact (Ruler.origin _).symm
  | succ n ih => rw [cursor,elapsed,move,ih,←Ruler.add]

theorem cost (c : Lane) (n : Nat) :
    elapsed c n+c.p≤(cursor c n).p ∧ (cursor c n).p≤4^n*c.p := by
  induction n with
  | zero => simp [cursor,elapsed]
  | succ n ih =>
    have a := limit (cursor c n)
    rw [elapsed,cursor,Nat.pow_succ',Nat.mul_assoc];omega

def start (x : Row) := base.view (frame x (align x))

def age (x : Row) (n : Nat) := align x+elapsed (start x) n

theorem time {x : Row} {t : Nat} (a : ∀ i≥5, x i=Ray.bank t i) (n : Nat) :
    (cursor (start x) n).x=frame x (age x n) ∧ age x n<64*4^n := by
  constructor
  · rw [at_phase]
    simp only [age,start,Lane.view,Ruler.add]
  have e := (aligned a).1
  have b := cost (start x) n
  rw [show (start x).p=64 from rfl,Nat.mul_comm (4^n)] at b
  unfold age;omega

/-- Initial period test, and the possible second test after correcting
one doubling column, both fit the same phase bound. -/
theorem probes {x : Row} {t : Nat} (a : ∀ i≥5, x i=Ray.bank t i) (n : Nat) :
    let c := cursor (start x) n
    age x n+c.p<64*4^(n+1) ∧
    age x n+correction c+c.lower.p<64*4^(n+1) := by
  let c := cursor (start x) n
  have b : c.p≤64*4^n := by
    have g := (cost (start x) n).2
    rw [show (start x).p=64 from rfl,Nat.mul_comm] at g
    exact g
  have f : correction c≤c.p := by unfold correction;split <;> omega
  have e := (time a n).2
  have u : c.lower.p=c.p+c.p := rfl
  change age x n+c.p<_ ∧ age x n+correction c+c.lower.p<_
  rw [Nat.pow_succ,←Nat.mul_assoc 64]
  omega

end Rule30.Two.Six.Rail
