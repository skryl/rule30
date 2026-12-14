import Rule30.CompassSweepRecurrence

/-!
Count adjacent record mismatches. Every command creates one at
the target and can remove at most one just below. A write to
address zero gives a strict increase. At a fresh highest write,
twice the number of promotions plus two bounds the count.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep

def count (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => count n k+(mismatch n k).toNat

def mass (n : Nat) := count n (n.log2+1)

theorem fullCount {n b : Nat} (h : blank n b) (k : Nat) (v : b≤k) :
    count n k=count n b := by
  induction k with
  | zero => rw [show b=0 by omega]
  | succ k ih =>
    by_cases a : b=k+1
    · rw [a]
    rw [count,ih (by omega),bits,h _ (by omega),h _ (by omega)]
    rfl

theorem measured {n b : Nat} (h : blank n b) : mass n=count n b := by
  have a : blank n (n.log2+1) := fun i hi => Watched.short _ _ (by omega)
  exact (fullCount a (b+n.log2+1) (by omega)).symm.trans (fullCount h _ (by omega))

theorem estimate (n k : Nat) :
    count n k≤2*(zeros n k).length+(!n.testBit k).toNat+(!n.testBit (k+1)).toNat := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [count,bits,more,List.length_append]
    cases a : n.testBit k <;> cases b : n.testBit (k+2) <;>
      simp [a,b] at ih ⊢ <;> omega

theorem before {n b : Nat} (h : b<target n) : count (step n) b=count n b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [count,count,ih (by omega),alters,decide_eq_false (by omega),decide_eq_false (by omega)]
    simp

theorem gained (n : Nat) :
    count n (target n+1)+(decide (target n=0)).toNat≤count (step n) (target n+1) := by
  rw [count,count,equal,creates]
  cases a : target n with
  | zero => simp [count]
  | succ k =>
    rw [count,count,before (by omega)]
    cases mismatch n k <;> simp <;> omega

theorem progressCount (n b : Nat) (h : target n<b) :
    count n b+(decide (target n=0)).toNat≤count (step n) b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases p : target n=b
    · rw [←p];exact gained n
    have := ih (by omega)
    rw [count,count,alters,decide_eq_false (by omega : b≠target n),decide_eq_false (by omega : b+1≠target n)]
    simp only [Bool.xor_false]
    omega

theorem nondecreasing (n : Nat) :
    mass n+(decide (target n=0)).toNat≤mass (step n) := by
  let b := n.log2+1
  have h : blank n b := fun i hi => Watched.short _ _ (by unfold b at hi;omega)
  have u : blank n (b+1) := fun i hi => h i (by omega)
  rw [measured u,measured (rises h)]
  exact progressCount n _ (Nat.lt_succ_of_le (bound h))

theorem cost {n : Nat} (h : blank n (target n)) : mass n≤2*depth n+2 := by
  have a := estimate n (target n)
  rw [h _ (by omega),h _ (by omega)] at a
  rw [measured h,depth]
  exact a

end Rule30.Rotor.Front.Pair.Compass.Sweep
