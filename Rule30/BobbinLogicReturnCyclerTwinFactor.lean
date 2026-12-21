import Rule30.BobbinLogicReturnCyclerTwinSlope

/-! Away from powers of five the mass divisibility along a path
imposes a bound on the observable displacement of the head. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
open Energy (mass)
set_option Elab.async false

variable {m k n i j : Nat}

theorem productMod (a : i%5≠0) (b : j%5≠0) : i*j%5≠0 := by
  rw [Nat.mul_mod]
  exact (show ∀ x y : Fin 5, x.val≠0 → y.val≠0 → x.val*y.val%5≠0 by decide)
    ⟨_,Nat.mod_lt i (by decide)⟩ ⟨_,Nat.mod_lt j (by decide)⟩ a b

theorem powerMod (a : m%5≠0) (n : Nat) : m^n%5≠0 := by
  induction n with
  | zero => rw [Nat.pow_zero];decide
  | succ n ih => rw [Nat.pow_succ];exact productMod ih a

theorem stripFive (a : m%5≠0) (e : m ∣ 5*k) : m ∣ k := by
  obtain ⟨q,h⟩ := e
  have f : q%5=0 := by
    apply Classical.byContradiction
    intro n
    have j := productMod a n
    rw [←h] at j
    omega
  obtain ⟨v,g⟩ := Nat.dvd_of_mod_eq_zero f
  rw [g,Nat.mul_left_comm m] at h
  exact ⟨v,Nat.eq_of_mul_eq_mul_left (by decide : 0<5) h⟩

theorem stripPower (a : m%5≠0) (e : m ∣ 5^n*k) : m ∣ k := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    exact ih (stripFive a e)

theorem splitRadix (p : 0<k) :
    (∃i, k=5^i) ∨ (∃m, 2≤m ∧ m%5≠0 ∧ m ∣ k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k=1
    · exact .inl ⟨0,by simpa using e⟩
    by_cases d : k%5=0
    · obtain ⟨u,h⟩ := Nat.dvd_of_mod_eq_zero d
      rcases ih u (by omega) (by omega) with ⟨i,r⟩|⟨m,b,f,g⟩
      · exact .inl ⟨i+1,by rw [Nat.pow_succ',h,r]⟩
      · exact .inr ⟨m,b,f,Nat.dvd_trans g (by rw [h]; exact Nat.dvd_mul_left ..)⟩
    · exact .inr ⟨k,by omega,d,Nat.dvd_refl k⟩

def gap (west : Bool) (l r : Nat) := if west then l-r else r-l

variable {σ : Type} {p : Table σ} {u : Program σ} {c t : Config σ} {l r : Nat}

theorem Path.factor (g : Path p c t l r) (a : passes p u) (e : (p t.state t.head).isSome=true)
    (west : Bool) (b : m%5≠0) (d : m ∣ u.radix) :
    m^gap west l r ∣ mass (unitAt (layoutAt u t) west) := by
  by_cases z : gap west l r=0
  · rw [z,Nat.pow_zero]; exact Nat.one_dvd _
  have j : l+r=2*away west l r+gap west l r := by
    cases west <;> simp only [gap,away,Bool.false_eq_true,if_false,if_true] at z ⊢ <;> omega
  have f := g.divides a e west
  rw [j,Nat.pow_add,Nat.mul_assoc] at f
  have k : 0<u.radix := Nat.lt_of_lt_of_le (by decide : 0<2) a.1
  have w : m^gap west l r ∣ u.radix^gap west l r := by
    obtain ⟨v,h⟩ := d
    rw [h,Nat.mul_pow]
    exact Nat.dvd_mul_right ..
  exact stripPower (powerMod b _) (Nat.dvd_trans w (Nat.dvd_of_mul_dvd_mul_left
    (Nat.pow_pos k) f))

theorem Path.vanish (g : Path p c t l r) (a : passes p u) (e : (p t.state t.head).isSome=true)
    (west : Bool) (b : m%5≠0) (d : m ∣ u.radix)
    (large : mass (unitAt (layoutAt u t) west)<m^gap west l r) :
    mass (unitAt (layoutAt u t) west)=0 :=
  Nat.eq_zero_of_not_pos (fun h => Nat.not_le.mpr large (Nat.le_of_dvd h (g.factor a e west b d)))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
