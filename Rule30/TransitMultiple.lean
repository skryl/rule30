import Rule30.TransitDivisor

/-!
A single arithmetic obstruction independent of order. Failure of
physical action coverage forces almost every seed of every order k
to have shift period divisible by 2k. The explicit exceptional set
bound has an exponential gap from the total number of seeds.
-/
namespace Rule30.Transit.Capacity
open Arithmetic Cuts PairBound

def limit (m k q : Nat) := (k+1)*size m k q

theorem Blocked.limit {m k q : Nat} {x y z : X} (h : Blocked m x y z)
    (pos : 0 < k) (le : 3*(m*q) ≤ k) {w : Nat → Tape} (e : ∀ i, Eligible k (w i)) :
    ¬ Exceeds w k 0 (Capacity.limit m k q) := by
  let dj (t : Nat) := Classical.choose (h.omission pos le (e t))
  have data (t : Nat) : dj t ≤ k ∧ m*q ≤ distance (m*q) (dj t) ∧
      distance (m*q) (dj t) + m*q ≤ k ∧
      Avoids m (distance (m*q) (dj t)) (tagged x z (dj t)) (tagged y z (dj t)) (w t) :=
    Classical.choose_spec (h.omission pos le (e t))
  let c (t : Nat) := code m k q (distance (m*q) (dj t)) (tagged x z (dj t))
    (tagged y z (dj t)) (w t)
  have small (t : Nat) : c t < size m k q :=
    code_lt (data t).2.1 (data t).2.2.1 (data t).2.2.2
  let r (t : Nat) := dj t * size m k q + c t
  have lt (t : Nat) : r t < Capacity.limit m k q :=
    joint (Nat.lt_succ_of_le (data t).1) (small t)
  rintro ⟨f,distinct⟩
  obtain ⟨a,b,ab,l,d⟩ := Cascade.duplicate (Capacity.limit m k q)
    (fun i => r (f i)) (fun i => lt (f i))
  obtain ⟨j,g⟩ := apart (small (f a)) (small (f b)) d
  have rb := (data (f b)).2.2.2
  unfold c at g
  rw [← j] at g rb
  have eq := code_eq (data (f a)).2.2.2 rb g
  apply distinct a b ab l
  intro i hi
  simpa only [atOffset,Nat.zero_add] using eq i hi

/-- Under a failure of physical action coverage the same marker
width m works for every order k, tap spacing and number of blocks.
Taking q = floor(k/(3m)) gives an exponential gap. -/
theorem failure_multiple (bad : ¬ Physical) :
    ∃ m, 0 < m ∧ ∀ k q, 0 < k → 3*(m*q) ≤ k →
      ∀ w, (∀ i, Eligible k (w i)) → ¬ Exceeds w k 0 (limit m k q) := by
  obtain ⟨m,x,y,z,hm,h⟩ := blocked_of_failure bad
  exact ⟨m,hm,fun _ _ pos le _ e => h.limit pos le e⟩

def ManyExceptions : Prop :=
  ∀ m, 0 < m → ∃ k q w, 0 < k ∧ 3*(m*q) ≤ k ∧
    (∀ i, Eligible k (w i)) ∧ Exceeds w k 0 (limit m k q)

theorem exceptions_physical (a : ManyExceptions) : Physical := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨m,hm,h⟩ := failure_multiple bad
  obtain ⟨k,q,w,pos,le,e,u⟩ := a m hm
  exact h k q pos le w e u

/-- In particular one may count ordinary register seeds. Neither
odd strided periods nor long orbits are required. -/
theorem ordinary_exceptions (test : ∀ m, 0 < m → ∃ k q w, 0 < k ∧ 3*(m*q) ≤ k ∧
    (∀ i, Wave (w i) k ∧ ∃ p, 0 < p ∧ (∀ j, w i (j+p) = w i j) ∧ ¬ 2*k ∣ p) ∧
    Exceeds w k 0 (limit m k q)) : Physical := by
  apply exceptions_physical
  intro m hm
  obtain ⟨k,q,w,pos,le,e,u⟩ := test m hm
  refine ⟨k,q,w,pos,le,fun i => ?_,u⟩
  obtain ⟨r,p,a,b,c⟩ := e i
  exact eligible_of_wave r a b c

theorem formula (m k q : Nat) :
    limit m k q = (k+1)*(2^(2*m)-1)^q*2^(k-2*m*q) := by
  unfold limit size rate
  rw [Nat.two_mul, Nat.add_mul m m q, Nat.mul_assoc]

end Rule30.Transit.Capacity
