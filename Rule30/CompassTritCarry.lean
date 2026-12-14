import Rule30.CompassTritDivide

/-!
Every equal pair before the target is 111. These are precisely
the low ternary twos. Their count determines whether adding one
carries through all d low digits.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (target mismatch)

def equalCount (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => equalCount n i+(!mismatch n i).toNat

def twos (n : Nat) := equalCount n (target n)

theorem skipCount (n b : Nat) :
    equalCount n (b+1)=equalCount (n/2) b+(!mismatch n 0).toNat := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have v : mismatch n (b+1)=mismatch (n/2) b := by
      rw [Sweep.bits,Sweep.bits,tail,tail]
    rw [equalCount,ih,v]
    conv => rhs;rw [equalCount]
    omega

theorem triple {n : Nat} (h : valid n) (a : 0<target n) :
    (if mismatch n 0 then code (n/2) else 3*code (n/2)+2)=code n := by
  have e := ((entry n).mp h).1
  have g := between a
  rw [Sweep.bits,head n]
  cases f : n.testBit 0 <;> cases y : n.testBit 1 <;> cases z : n.testBit 2 <;>
    simp [accept,put,f,z,y] at e g ⊢

theorem next {n : Nat} (a : 0<target n) :
    twos n=twos (n/2)+(!mismatch n 0).toNat := by
  rw [twos,twos,←skip a,skipCount]

theorem powers (d c : Nat) : 3^(d+1) ∣ 3*c ↔ 3^d ∣ c := by
  rw [Nat.pow_succ']
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide),Nat.mul_dvd_mul_left _⟩

theorem through {n : Nat} (v : valid n) (d : Nat) : 3^d ∣ code n+1 ↔ d≤twos n := by
  have p (b n d : Nat) (h : valid n) (u : target n≤b) : 3^d ∣ code n+1 ↔ d≤twos n := by
    induction b generalizing n d with
    | zero =>
      have e : target n=0 := by omega
      rw [twos,e,low e,show equalCount n 0=0 from rfl]
      cases d with
      | zero => simp
      | succ d =>
        have f : ¬3^(d+1) ∣ 3*code (n/2)+(n.testBit 1).toNat+1 := by
          intro a
          have k := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
            (Nat.pow_dvd_pow 3 (show 1≤d+1 by omega)) a)
          rw [Nat.pow_one] at k
          cases t : n.testBit 1 <;> rw [t] at k <;> simp at k <;> omega
        simp [f]
    | succ b ih =>
      by_cases e : target n=0
      · have t : 3^d ∣ code n+1 ↔ d≤twos n := ih n d h (by omega)
        exact t
      have a : 0<target n := by omega
      have g := skip a
      have j := ih (n/2) (h:=((entry n).mp h).2) (u:=by omega)
      rw [←triple h a,next a]
      cases mismatch n 0
      · rw [if_neg (by decide),show 3*code (n/2)+2+1=3*(code (n/2)+1) by omega]
        cases d with
        | zero => simp
        | succ d => rw [powers,j];simp
      rw [if_pos rfl,j];simp
  exact p _ n d v (Nat.le_refl _)

theorem zeroTest {n : Nat} (v : valid n) (d : Nat) :
    (registers d n).y=0 ↔ d≤twos n := (carry d _).trans (through v d)

end Rule30.Rotor.Front.Pair.Compass.Trit
