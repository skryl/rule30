import Rule30.CompassTritEdge

/-!
On valid ranks, a positive target moves one mismatch right by one.
A zero target creates one at the first site. The sum of the occupied
positive positions therefore increases by exactly one per command.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (mismatch target mass blank)

def weight (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => weight n i+(i+1)*(mismatch n i).toNat

def moment (n : Nat) := weight n (n.log2+1)

theorem limit (n b : Nat) : Sweep.count n b≤b ∧
    Sweep.count n b*(Sweep.count n b+1)≤2*weight n b := by
  induction b with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ b ih =>
    rw [Sweep.count,weight]
    cases mismatch n b
    · simp only [Bool.toNat_false,Nat.add_zero,Nat.mul_zero]
      omega
    rw [Bool.toNat_true,Nat.mul_one,Nat.mul_succ (Sweep.count n b+1),
      Nat.succ_mul (Sweep.count n b)]
    omega

theorem quadratic (n : Nat) : mass n*(mass n+1)≤2*moment n :=
  (limit n _).2

theorem full {n b : Nat} (h : blank n b) (k : Nat) (v : b≤k) :
    weight n k=weight n b := by
  induction k with
  | zero => rw [show b=0 by omega]
  | succ k ih =>
    by_cases a : b=k+1
    · rw [a]
    rw [weight,ih (by omega),Sweep.bits,h _ (by omega),h _ (by omega)]
    simp

theorem measured {n b : Nat} (h : blank n b) : moment n=weight n b := by
  have a : blank n (n.log2+1) := fun i hi => Watched.short _ _ (by omega)
  exact (full a (b+n.log2+1) (by omega)).symm.trans (full h _ (by omega))

theorem preceding {n : Nat} (h : valid n) {j : Nat} (a : target n=j+1) :
    mismatch n j=true := by
  have u : n.testBit (j+1)=false := by rw [←a];exact (Sweep.valid n).1
  have g := Sweep.gap (by omega : j<target n)
  have p := h j
  rw [Sweep.bits]
  cases e : n.testBit j <;> cases f : n.testBit (j+2) <;> simp_all

theorem before {n b : Nat} (h : b<target n) : weight (step n) b=weight n b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [weight,weight,ih (by omega),Sweep.alters,decide_eq_false (by omega),decide_eq_false (by omega)]
    simp

theorem changed {n : Nat} (v : valid n) :
    weight (step n) (target n+1)=weight n (target n+1)+1 ∧
    Sweep.count (step n) (target n+1)=Sweep.count n (target n+1)+(decide (target n=0)).toNat := by
  rw [weight,weight,Sweep.count,Sweep.count,Sweep.equal,Sweep.creates]
  cases u : target n with
  | zero => simp [weight,Sweep.count]
  | succ j =>
    rw [weight,weight,Sweep.count,Sweep.count,before (by omega),Sweep.before (by omega),
      Sweep.alters,preceding v u,u]
    simp
    omega

end Rule30.Rotor.Front.Pair.Compass.Trit
