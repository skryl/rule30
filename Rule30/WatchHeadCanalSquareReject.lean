import Rule30.WatchHeadCanalSquarePhase

/-! The low six digits begin with neither possible nonempty
Queue encoding, at any candidate address. -/
namespace Rule30.SparseTag.Square
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
set_option maxRecDepth 4500

private theorem single {k j x : Nat} (p : x%2^(k+1)=2^k) (q : x%2^(j+1)=2^j) : j=k := by
  have f (m n : Nat) (h : x%2^(m+1)=2^m) (g : x%2^(n+1)=2^n) : n≤m := by
    apply Nat.le_of_not_lt
    intro l
    rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : m+1≤n+1)),g,
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 l)] at h
    exact Nat.ne_of_gt (Nat.two_pow_pos m) h.symm
  exact Nat.le_antisymm (f _ _ p q) (f _ _ q p)

private theorem gap7 {k x y : Nat} (d : 2^(k+6)∣y) (h : x+7*2^k=y)
    (j : Nat) (b : Bool) (v : Bits) :
    x%2^(j+6)≠launch j (b::v)%2^(j+6) := by
  have r : x%2^(k+6)=2^k*57 := by
    have w : 2^(k+6)=2^k*64 := Nat.pow_add 2 k 6
    have e : x+7*2^k+2^k*57=x+2^(k+6) := by omega
    have f := congrArg (fun a => a%2^(k+6)) e
    dsimp only at f
    have := Nat.two_pow_pos k
    rw [h,←Nat.mod_add_mod y,Nat.mod_eq_zero_of_dvd d,Nat.zero_add,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at f
    exact f.symm
  have u : x%2^(k+1)=2^k := by
    rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤k+6)),r,
      Nat.pow_succ,Nat.mul_mod_mul_left]
    exact Nat.mul_one _
  intro f
  have l : x%2^(j+1)=2^j := by
    have t := Nat.pow_dvd_pow 2 (by omega : j+1≤j+6)
    rw [←Nat.mod_mod_of_dvd _ t,f,Nat.mod_mod_of_dvd _ t,Rotor.Front.Pair.Compass.Queue.Fast.digit]
  have t := single u l
  subst j
  rw [r,formula,Nat.pow_add,Nat.mul_mod_mul_left] at f
  have z := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) f
  rw [digit,show 2^6=64 from rfl] at z
  cases b <;> simp at z <;> omega

theorem lowerRank (n i : Nat) (z : Bool) (l : i≤n) :
    2^(level n i+3+6)∣launch 0 (defect n i z)+age n+Octet.factor z*2^(level n i) := by
  obtain ⟨r,h,_⟩ := expandGap n i l
  have a := corrected n i z l
  rw [h,Nat.mul_add,←Nat.add_assoc] at a
  have b := alignedRank n i l
  rw [←a] at b
  have d : 2^(level n i+3+6)∣Octet.factor z*(2^(level n i+23)*r) :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 2 (by omega : level n i+3+6≤level n i+23)) _) _
  have g := Nat.mod_eq_zero_of_dvd b
  rw [←Nat.add_mod_mod _ (Octet.factor z*(2^(level n i+23)*r)),Nat.mod_eq_zero_of_dvd d,Nat.add_zero] at g
  exact Nat.dvd_of_mod_eq_zero g

theorem noTape (n i : Nat) (z : Bool) (l : i≤n) {q : Clock}
    (e : q.E=launch 0 (defect n i z)) (j : Nat) (b : Bool) (v : Bits) :
    q.parse (q.row (age n)) j (b::v)=false := by
  have d := lowerRank n i z l
  rw [←e] at d
  cases z
  · rw [show Octet.factor false=8 from rfl,Nat.mul_comm 8,
      show 8=2^3 from rfl,←Nat.pow_add] at d
    exact Strike.Bad.excludes (Strike.bad d (.inr (by rw [Strike.Gap]))) j b v
  apply Bool.eq_false_iff.mpr
  intro a
  rw [Clock.parse,q.test] at a
  have t := Nat.pow_dvd_pow 2 (by unfold precision;rw [List.length_cons];omega :
    j+6≤precision j (b::v))
  have w := Nat.dvd_trans
    (Nat.pow_dvd_pow 2 (by omega : level n i+6≤level n i+3+6)) d
  exact gap7 (x:=q.E+age n) w rfl j b v (by
    rw [←Nat.mod_mod_of_dvd _ t,a,Nat.mod_mod_of_dvd _ t])

end Rule30.SparseTag.Square
