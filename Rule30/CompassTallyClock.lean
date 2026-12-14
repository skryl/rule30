import Rule30.CompassPulseEncoding
import Rule30.WatchHeadSplitHeader

/-!
The launches are at the triangular numbers n(2n+1) of index 2n.
The differences grow, so every physical carry finishes before the
next launch, even when it reaches a previously unvisited address.
The shift preserves binary divisibility and can be decoded from
the same number of low bits.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally
open Odometer (first first_spec)

def stamp (n : Nat) := n*(2*n+1)
def rank (b : Nat) := stamp (b+1)
def stride (b : Nat) := 4*b+7

theorem difference (n d : Nat) :
    stamp (n+d)=stamp n+d*(2*(2*n+d)+1) := by
  simp only [stamp,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_comm,Nat.mul_left_comm]
  rw [show n*(d*(2*2))=n*(d*2)+n*(d*2) by rw [Nat.mul_two 2,Nat.mul_add,Nat.mul_add]]
  omega

theorem jump (b : Nat) : rank (b+1)=rank b+stride b := by
  rw [rank,rank,difference (b+1) 1,Nat.one_mul,stride]
  omega

theorem odd_mul (a b : Nat) : a*(2*b+1)%2=a%2 := by
  rw [Nat.mul_mod,show (2*b+1)%2=1 by omega,Nat.mul_one,Nat.mod_mod]

theorem divisible (a b w : Nat) : 2^w ∣ a*(2*b+1) ↔ 2^w ∣ a := by
  refine ⟨?_,fun p => Nat.dvd_trans p (Nat.dvd_mul_right ..)⟩
  induction w generalizing a with
  | zero => simp
  | succ w ih =>
    rw [Nat.pow_succ']
    intro h
    have d := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right ..) h)
    rw [odd_mul] at d
    obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero d
    rw [Nat.mul_assoc] at h
    exact Nat.mul_dvd_mul_left _ (ih _ (Nat.dvd_of_mul_dvd_mul_left (by decide) h))

theorem factor (b j : Nat) : 2^j ∣ rank b ↔ 2^j ∣ b+1 :=
  divisible ..

private theorem restore_mod {n d k : Nat} (h : (n+d)%k=n%k) : k ∣ d := by
  have q := Nat.mod_add_div (n+d) k
  rw [h] at q
  have v : k*(n/k)+d=k*((n+d)/k) := by
    have u := Nat.mod_add_div n k
    omega
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right k (n/k))).mpr ⟨_,v⟩

theorem modulus (n d w : Nat) :
    stamp (n+d)%2^w=stamp n%2^w ↔ (n+d)%2^w=n%2^w := by
  rw [difference]
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := (divisible ..).mp (restore_mod h)
    rw [Nat.add_mul_mod_self_left]
  intro h
  obtain ⟨k,rfl⟩ := restore_mod h
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem congruent (b c w : Nat) :
    rank b%2^w=rank c%2^w ↔ b%2^w=c%2^w := by
  have aux (x y : Nat) (h : y≤x) :
      rank x%2^w=rank y%2^w ↔ x%2^w=y%2^w := by
    have k := modulus (y+1) (x-y) w
    rw [show y+1+(x-y)=x+1 by omega] at k
    rw [rank,rank,k]
    constructor
    · intro e
      rw [show x+1=y+1+(x-y) by omega] at e
      obtain ⟨i,p⟩ := restore_mod e
      rw [show x=y+2^w*i by omega,Nat.add_mul_mod_self_left]
    intro e
    rw [←Nat.mod_add_mod,e,Nat.mod_add_mod]
  rcases Nat.le_total c b with h|h
  · exact aux b c h
  rw [eq_comm,aux c b h,eq_comm]

theorem found {t : Arithmetic.Tape} {n k : Nat} (lt : k≤n)
    (high : t k=true) (low : ∀ i<k, t i=false) : first t n=k := by
  obtain ⟨_,a,b⟩ := first_spec t n
  by_cases h : first t n < k
  · have := b (low _ h)
    omega
  by_cases g : k<first t n
  · have e : t k=false := a k g
    rw [high] at e
    contradiction
  omega

def invert (w value : Nat) :=
  first (fun i => decide (rank i%2^w=value)) (2^w-1)

theorem inverted (b w : Nat) : invert w (rank b%2^w)=b%2^w := by
  have h := Nat.mod_lt b (Nat.two_pow_pos w)
  apply found (by omega)
  · exact decide_eq_true ((congruent _ _ w).mpr (Nat.mod_mod ..))
  intro i hi
  exact decide_eq_false fun e => by
    have u := (congruent i b w).mp e
    rw [Nat.mod_eq_of_lt (by omega : i<2^w)] at u
    omega

end Rule30.Rotor.Front.Pair.Compass.Tally
