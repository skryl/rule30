import Rule30.CompassQueueBand

/-!
The only clock input here is the board's fixed P. The next contact
is the first positive strobe satisfying a finite physical comparison.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Panel
open Ruler (frame)
variable (q : Panel)

def after (x : Row) (t : Nat) := frame x (q.P*t)

def First (x : Row) (p : Row → Bool) (t : Nat) : Prop :=
  0<t ∧ p (q.after x t)=true ∧ ∀ u, 0<u → u<t → p (q.after x u)=false

def Restore (x : Row) (k : Nat) (y : Row) (t : Nat) :=
  q.First y (fun z => q.matchesAt z x k) t

theorem origin (x : Row) : q.after x 0=x := by rw [after,Nat.mul_zero,Ruler.origin]

theorem plus (x : Row) (s t : Nat) :
    q.after x (s+t)=q.after (q.after x s) t := by
  rw [after,Nat.mul_add,Ruler.add];rfl

theorem clock (s t : Nat) :
    q.after (q.stream s) t=q.stream (s+t) := q.offset _ _

theorem firstUnique {x : Row} {p : Row → Bool} {t u : Nat}
    (a : q.First x p t) (b : q.First x p u) : t=u := by
  by_cases v : t<u
  · have := b.2.2 t a.1 v
    rw [a.2.1] at this;contradiction
  by_cases v : u<t
  · have := a.2.2 u b.1 v
    rw [b.2.1] at this;contradiction
  omega

theorem firstClear {j s : Nat} (a : 2^j ∣ s) :
    q.First (q.stream s) (q.clear j) (2^j) := by
  refine ⟨Nat.two_pow_pos _,?_,?_⟩
  · rw [q.clock,q.reset]
    exact Nat.dvd_add a (Nat.dvd_refl _)
  intro u hu hi
  rw [q.clock,Bool.eq_false_iff,Ne,q.reset]
  intro h
  have := Nat.le_of_dvd hu ((Nat.dvd_add_iff_right a).mpr h)
  omega

/-- At an aligned phase, the first strictly later match to an old
positive phase d up to and including one period is exactly d away. -/
theorem firstRestore {k s d : Nat} (a : 2^k ∣ s) (b : 0<d) (c : d≤2^k) :
    q.Restore (q.stream d) k (q.stream s) d := by
  refine ⟨b,?_,?_⟩
  · rw [q.clock,Nat.add_comm,q.period]
    exact a
  intro u hu hi
  rw [q.clock,Bool.eq_false_iff,Ne,q.band]
  intro h
  have g : q.matchesAt (q.stream d) (q.stream u) k=true := by
    rw [q.band]
    intro i lo up
    rw [←h i lo up]
    obtain ⟨m,rfl⟩ := a
    rw [Nat.add_comm]
    exact q.periodic _ _ _ i lo
  rw [show d=u+(d-u) by omega,q.period] at g
  have := Nat.le_of_dvd (by omega : 0<d-u) g
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Panel
