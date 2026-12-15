import Rule30.TwoRenewCompareEdit

/-!
Two directions of stationary steering. A single bad bit on the
unique matching candidate destroys a coprime search. For periods
q,q and starts 0,1, the low bit on either side of any candidate
is sufficient to create a hit. All residual ticks are covered.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback.Five (detector)

private theorem separation {a b x y i k : Nat} (c : Nat.gcd (a+1) (b+1)=1)
    (m : Match a b x y i) (n : Match a b x y k) (l : i≤k) :
    b+1 ∣ k-i := by
  have e := ((exact_match _ _ _ _ _).mp n).trans ((exact_match _ _ _ _ _).mp m).symm
  have u : visit a x i≤visit a x k := Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _
  have d := (difference_mod _ _ _ u).mpr e
  rw [visit,visit,Nat.add_sub_add_left,←Nat.mul_sub] at d
  rw [←Nat.dvd_gcd_mul_iff_dvd_mul,Nat.gcd_comm,c,Nat.one_mul] at d
  exact d

theorem unique_match {a b x y i k : Nat} (c : Nat.gcd (a+1) (b+1)=1)
    (l : i<b+1) (r : k<b+1) (m : Match a b x y i) (n : Match a b x y k) : i=k := by
  rcases Nat.lt_trichotomy i k with z|z|z
  · have := Nat.le_of_dvd (show 0<k-i by omega) (separation c m n (by omega))
    omega
  · exact z
  have := Nat.le_of_dvd (show 0<i-k by omega) (separation c n m (by omega))
  omega

private theorem spoiled (s : Bool) {a b n j : Nat} (p : j<n) (h : equal a b n=true) :
    equal (toggleIf (!s) a j) (toggleIf s b j) n≠true := by
  intro e
  have v := (equal_bits _ _ _).mp e j p
  rw [equal_here,equal_here,(equal_bits _ _ _).mp h j p] at v
  cases s <;> cases u : b.testBit j <;> simp [reverseIf,u] at v

theorem reject {a b x y i j : Nat} (c : Nat.gcd (a+1) (b+1)=1)
    (l : i<b+1) (p : j<width b) (m : Match a b x y i) (s : Bool) (t : Nat) :
    ¬detector.fires (run (modified a b x y i j s) t) := by
  rw [(switch a b x y s l p).2]
  rintro ⟨_,k,r,e⟩
  by_cases u : k=i
  · subst k
    simp only [replace,if_true] at e
    exact spoiled s p m e
  simp only [replace,if_neg u] at e
  exact u (unique_match c l r m e).symm

theorem unedited {a b : Nat} (c : Nat.gcd (a+1) (b+1)=1) (x y t : Nat) :
    detector.fires (run ((station a b x y).row []) t) ↔ t=13*(2049*(turns b+106))+4 := by
  rw [divides,c,and_iff_left (Nat.one_dvd _)]

theorem absent {b : Nat} (c : 0<b) (t : Nat) :
    ¬detector.fires (run ((station b b 0 1).row []) t) := by
  rw [divides,Nat.gcd_self,show gap 0 1=1 by rfl]
  exact fun h => by have := Nat.eq_one_of_dvd_one h.2;omega

theorem force {b i : Nat} (c : 0<b) (l : i<b+1) (s : Bool) (t : Nat) :
    detector.fires (run (modified b b 0 1 i 0 s) t) ↔
      rawTick b i 0 s+t=13*(2049*(turns b+106))+4 := by
  have p : 0<width b := by rw [width,if_neg (by omega)];omega
  rw [(switch b b 0 1 s l p).2]
  apply and_iff_left
  refine ⟨i,l,?_⟩
  have u : xs b b 0 i=0 := by simp [xs,visit]
  have v : ys b 1 i=1 := Nat.mod_eq_of_lt (by omega)
  simp only [replace,if_true,u,v]
  rw [equal_bits]
  intro j _
  cases s <;> rfl

end Rule30.Two.Renewal.Compare
