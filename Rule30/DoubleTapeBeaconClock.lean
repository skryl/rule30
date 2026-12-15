import Rule30.DoubleTapeBeaconView

/-! Matching a complete turn of the two columns synchronizes
the phase exactly. The arithmetic check only uses trial divisors
up to 302, independently of all Rule 30 calculations. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
set_option Elab.async false

set_option maxRecDepth 4096 in
private theorem trial : ∀ d : Fin 303, 2≤d.val → period%d.val≠0 := by
  decide +kernel

private theorem factor {d : Nat} (p : d ∣ period) : d=1 ∨ d=period := by
  have big (n : Nat) (lo : 2≤n) (e : n ∣ period) : 303≤n := by
    by_cases lt : n<303
    · exact False.elim (trial ⟨n,lt⟩ lo (Nat.dvd_iff_mod_eq_zero.mp e))
    omega
  obtain ⟨k,e⟩ := p
  have a : 0<period := by decide
  by_cases d1 : d≤1
  · left
    cases d with
    | zero => rw [Nat.zero_mul] at e;omega
    | succ d => omega
  by_cases k1 : k≤1
  · right
    cases k with
    | zero => rw [Nat.mul_zero] at e;omega
    | succ k => rw [show k=0 by omega,Nat.mul_one] at e;exact e.symm
  have r := Nat.mul_le_mul (big d (by omega) ⟨k,e⟩)
    (big k (by omega) ⟨d,e.trans (Nat.mul_comm _ _)⟩)
  rw [←e] at r
  unfold period at r
  omega

private def repeats (f : Nat → Bool × Bool) (d : Nat) := ∀ i, f (i+d)=f i

private theorem repetitions {f : Nat → Bool × Bool} {d : Nat} (a : repeats f d) (n i : Nat) :
    f (i+d*n)=f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,a,ih]

private theorem common {f : Nat → Bool × Bool} {d k : Nat} (a : repeats f d) (b : repeats f k) :
    repeats f (d.gcd k) := by
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    by_cases z : d=0
    · rwa [z,Nat.gcd_zero_left]
    rw [Nat.gcd_rec]
    apply ih _ (Nat.mod_lt k (by omega)) _ a
    intro i
    rw [←repetitions a (k/d) (i+k%d),Nat.add_assoc,Nat.mod_add_div,b]

theorem Ready.phase {x : Row} (h : Ready x) {t : Nat}
    (matchTurn : ∀ u, u<period → watch x (t+u)=watch x u) : period ∣ t := by
  have all : repeats (watch x) t := by
    intro i
    rw [h.rotate h (i+t),h.rotate h i,←matchTurn (i%period) (Nat.mod_lt _ (by decide))]
    rw [h.rotate h (t+i%period),Nat.add_comm i t,Nat.add_mod t (i%period),
      Nat.mod_mod,←Nat.add_mod]
  have s := common all (show repeats (watch x) period from h.periodic)
  rcases factor (Nat.gcd_dvd_right t period) with r|r
  · rw [r] at s
    apply False.elim
    apply h.varies
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (s n).trans ih
  exact Nat.gcd_eq_right_iff_dvd.mp r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
