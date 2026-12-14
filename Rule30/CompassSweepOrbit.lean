import Rule30.CompassSweepVisit

/-!
The rank increases without bound. A new highest bit cannot be
created on two consecutive commands above the first level. This
slower upper bound on growth will force low-address returns.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (Words state)

def label (n m : Nat) := iterateSource step n m

theorem serial (u : Words) (m : Nat) :
    iterateSource next u m=state (label u.rank m) := by
  induction m generalizing u with
  | zero => exact (Gray.atRank u).symm
  | succ m ih => rw [iterateSource,ih,advance];rfl

theorem base (n : Nat) : label n 0=n := rfl

theorem plus (n a b : Nat) : label n (a+b)=label (label n a) b := by
  induction a generalizing n with
  | zero => rw [base,Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (step n)

theorem succ (n m : Nat) : label n (m+1)=step (label n m) := plus n m 1

theorem increase (n m : Nat) : n+m≤label n m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have u := progress (label n m)
    rw [succ];omega

def blank (n b : Nat) := ∀ i≥b, n.testBit i=false

theorem clears (n b : Nat) : blank n b ↔ n<2^b := by
  constructor
  · intro h
    have z : n%2^b=n := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases p : i<b
      · rw [decide_eq_true p,Bool.true_and]
      rw [h i (by omega),Bool.and_false]
    exact z ▸ Nat.mod_lt n (Nat.two_pow_pos b)
  intro h i hi
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

theorem bound {n b : Nat} (h : blank n b) : target n≤b := minimal (h _ (by omega)) (h _ (by omega))

theorem under {n b : Nat} (h : blank n b) (v : target n<b) : blank (step n) b := by
  intro i hi
  rw [upper (by omega),h i hi]

theorem rises {n b : Nat} (h : blank n b) : blank (step n) (b+1) :=
  under (fun i hi => h i (by omega)) (Nat.lt_succ_of_le (bound h))

theorem after {n k : Nat} (h : blank n (k+1)) (v : target n=k+1) :
    n.testBit k=true ∧ (step n).testBit k=false ∧ (step n).testBit (k+2)=false ∧
      target (step n)≤k := by
  have e := h (k+2) (by omega)
  have a : n.testBit k=true := by
    cases f : n.testBit k
    · have := minimal f e
      omega
    rfl
  have b : (step n).testBit k=false := by rw [lower (by omega),a];rfl
  have c : (step n).testBit (k+2)=false := by rw [upper (by omega),e]
  exact ⟨a,b,c,minimal b c⟩

theorem pair {n b : Nat} (h : blank n b) (a : 0<b) : blank (step (step n)) (b+1) := by
  cases b with
  | zero => contradiction
  | succ k =>
    by_cases v : target n=k+1
    · have e := (after h v).2.2.2
      exact under (rises h) (by omega)
    have := bound h
    exact rises (under h (by omega))

theorem width {n b : Nat} (h : blank n b) (a : 0<b) (m : Nat) :
    blank (label n (2*m)) (b+m) := by
  induction m with
  | zero => simpa [base] using h
  | succ m ih =>
    rw [Nat.mul_succ,show 2*m+2=2*m+1+1 by omega,succ,succ]
    exact pair (b:=b+m) ih (show 0<b+m by omega)

end Rule30.Rotor.Front.Pair.Compass.Sweep
