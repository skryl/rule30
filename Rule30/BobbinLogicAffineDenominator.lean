import Rule30.BobbinLogicAffineTest

/-! Whole-number division on the five phases can only sustain
denominators which are powers of five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Affine
set_option Elab.async false

private theorem nonzero {a b : Nat} (ha : a%5≠0) (hb : b%5≠0) : (a*b)%5≠0 := by
  rw [Nat.mul_mod]
  have f (x y : Fin 5) : x.val≠0 → y.val≠0 → (x.val*y.val)%5≠0 := by decide +revert
  exact f (phase a) (phase b) ha hb

private theorem power {a : Nat} (h : a%5≠0) (k : Nat) : (a^k)%5≠0 := by
  induction k with
  | zero => rw [Nat.pow_zero];decide
  | succ k ih => rw [Nat.pow_succ];exact nonzero ih h

private theorem remove {a : Nat} (ha : a%5≠0) (c k : Nat) (g : a ∣ c*5^k) :
    a ∣ c := by
  induction k with
  | zero => simpa using g
  | succ k ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at g
    obtain ⟨x,e⟩ := g
    have h : x%5=0 := by
      apply Classical.byContradiction
      intro p
      exact nonzero ha p (by rw [←e];omega)
    obtain ⟨b,rfl⟩ := Nat.dvd_of_mod_eq_zero h
    apply ih
    refine ⟨b,Nat.mul_right_cancel (by decide : 0<5) ?_⟩
    rw [e,Nat.mul_comm 5,←Nat.mul_assoc]

def Power (d : Nat) := ∃i,d=5^i

theorem factor (d : Nat) (p : 0<d) (h : ¬Power d) :
    ∃r,1<r ∧ r%5≠0 ∧ r ∣ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases a : d%5=0
    · have b := Nat.dvd_of_mod_eq_zero a
      have c := Nat.div_mul_cancel b
      obtain ⟨r,m,n,u⟩ := ih (d/5) (Nat.div_lt_self p (by decide)) (by omega) (by
        rintro ⟨i,e⟩
        exact h ⟨i+1,by rw [Nat.pow_succ,←e,c]⟩)
      exact ⟨r,m,n,Nat.dvd_trans u ⟨5,c.symm⟩⟩
    have g : d≠1 := fun e => h ⟨0,e⟩
    exact ⟨d,by omega,a,Nat.dvd_refl _⟩

private theorem large (r : Nat) (h : 1<r) (n : Nat) : n < r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have e := Nat.mul_le_mul_left (r^n) (show 2 ≤ r by omega)
    omega

/-- Every layout has at most B highs per input unit. Just B successive
exact divisions by this denominator already require unbounded time. -/
theorem denominator (B H d : Nat) (p : 0<d)
    (hit : Reaches B H (5^H*(d^B*point B H 0)) (5^H*point B H 0)) :
    Power d := by
  apply Classical.byContradiction
  intro h
  obtain ⟨A,pos,few,_,e⟩ := rigid (b:=0) (e:=5^H) (t:=point B H 0)
    (H:=H) (r:=H) (by omega) (Nat.lt_succ_self _) (Nat.add_zero _) hit
  obtain ⟨r,m,n,u⟩ := factor d p h
  obtain ⟨y,dy⟩ := u
  have g : r^B ∣ d^B := ⟨y^B,by rw [dy,Nat.mul_pow]⟩
  have b := remove (power n B) A H (Nat.dvd_trans g e)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_dvd pos b) few) (large r m B)

end Rule30.ForwardLoom.Bobbin.Fifo.Affine
