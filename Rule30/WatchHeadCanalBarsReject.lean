import Rule30.WatchHeadCanalBarsCode

/-! Every nonmarked member is outside all nonempty raw parses
at its corresponding contact, even when the contact bit is high. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Pivot (domain missing)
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

variable (n : Nat) (xs w : Bits)

theorem scaledResidue (p : domain n w) (k : Nat) (l : k+6≤address n) :
    let q := clock n xs w
    (q.E+epoch n xs)%2^(168*xs.length+k+6)=
      scale xs.length*((launch 0 w+age n)%2^(k+6)) := by
  have d : scale xs.length*2^(k+6)∣bias n xs.length (highs xs) :=
    Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 l)) (away ..)
  dsimp only
  rw [initialRank n xs w p,map,Nat.add_assoc (168*xs.length),Nat.pow_add,←scale,
    ←Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd d,Nat.zero_add,Nat.mul_mod_mul_left]

theorem stretchBad (p : domain n w) (k : Nat) (l : k+6≤address n)
    (h : Strike.Bad k (launch 0 w+age n)) :
    Strike.Bad (168*xs.length+k) ((clock n xs w).E+epoch n xs) := by
  obtain ⟨r,t,u⟩ := h
  refine ⟨r,t,?_⟩
  rw [scaledResidue n xs w p k l,u,scale,←Nat.mul_assoc,←Nat.pow_add]

theorem lowGap (i : Nat) (z : Bool) (h : i<n) :
    let q := clock n xs (defect n i z)
    2^(168*xs.length+level n i+3+6)∣
      q.E+epoch n xs+Octet.factor z*2^(168*xs.length+level n i) := by
  have l := earlierBound n i (Nat.le_of_lt h)
  have p : domain n (defect n i z) := .inl (.inr ⟨i,h,z,rfl⟩)
  have d : scale xs.length*2^(level n i+3+6)∣bias n xs.length (highs xs) := by
    apply Nat.dvd_trans _ (away ..)
    apply Nat.mul_dvd_mul_left
    exact Nat.pow_dvd_pow 2 (by simp only [level,address,index];omega)
  have r := Nat.mul_dvd_mul_left (scale xs.length) (lowerRank n i z (Nat.le_of_lt h))
  dsimp only
  rw [initialRank n xs _ p,map,
    show 168*xs.length+level n i+3+6=168*xs.length+(level n i+3+6) by omega,
    Nat.pow_add 2 (168*xs.length) _,Nat.pow_add 2 (168*xs.length) _,←scale,
    Nat.mul_left_comm (Octet.factor z) (scale xs.length),Nat.add_assoc (bias n xs.length (highs xs)),←Nat.mul_add]
  exact Nat.dvd_add d r

theorem noTape (i : Nat) (z : Bool) (l : i<n) (j : Nat) (b : Bool) (v : Bits) :
    let q := clock n xs (defect n i z)
    q.parse (q.row (epoch n xs)) j (b::v)=false := by
  have d := lowGap n xs i z l
  dsimp only at d ⊢
  cases z
  · rw [show Octet.factor false=8 from rfl,Nat.mul_comm 8,show 8=2^3 from rfl,←Nat.pow_add] at d
    exact Strike.Bad.excludes (Strike.bad d (.inr (by rw [Strike.Gap]))) j b v
  apply Bool.eq_false_iff.mpr
  intro a
  rw [Clock.parse,Clock.test] at a
  have t := Nat.pow_dvd_pow 2 (by unfold precision;rw [List.length_cons];omega :
    j+6≤precision j (b::v))
  have u := Nat.dvd_trans (Nat.pow_dvd_pow 2
    (by omega : 168*xs.length+level n i+6≤168*xs.length+level n i+3+6)) d
  exact gap7 (x:=(clock n xs (defect n i true)).E+epoch n xs) u rfl j b v (by
    rw [←Nat.mod_mod_of_dvd _ t,a,Nat.mod_mod_of_dvd _ t])

theorem noOpen (i : Nat) (u : i≤n) (j : Nat) (b : Bool) (v : Bits) :
    let q := clock n xs (missing n i)
    q.parse (q.row (epoch n xs)) j (b::v)=false := by
  have p : domain n (missing n i) := .inr ⟨i,u,rfl⟩
  by_cases h : i<n
  · have g := earlierBound n i u
    have l : level n i+3+6≤address n := by simp only [level,address,index];omega
    exact Strike.Bad.excludes (stretchBad n xs _ p _ l (Pivot.markedGap n i h)) j b v
  exact Strike.Bad.excludes (stretchBad n xs _ p _ (Pivot.enough n) (Pivot.plainGap n i (by omega))) j b v

theorem rejected (p : domain n w) (e : w≠intact n) (j : Nat) (b : Bool) (v : Bits) :
    let q := clock n xs w
    q.parse (q.row (epoch n xs)) j (b::v)=false := by
  rcases p with (f|⟨i,l,z,rfl⟩)|⟨i,l,rfl⟩
  · exact False.elim (e f)
  · exact noTape n xs i z l j b v
  exact noOpen n xs i l j b v

end Rule30.SparseTag.Square.Bars
