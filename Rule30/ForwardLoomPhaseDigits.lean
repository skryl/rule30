import Rule30.ForwardLoomPhaseInterval

/-! The fixed strobe rate leaves some input-dependent rank
digits in a terminal sample. Their starting indices avoid the
length marker of the two affine arms. -/
namespace Rule30.SparseTag.Tuned

def bump (m : Nat) := 2^(115+42*m)*262143
def lead (b : Bool) := if b then 0 else 2^31*134217727

theorem middleRank (m : Nat) :
    2*bump m=2^28*ForwardLoom.Weights.inputShift m := by
  unfold bump ForwardLoom.Weights.inputShift
  rw [show 115+42*m=73+42*(m+1) by omega,Nat.pow_add 2 73]
  rw [show (4194288:Nat)=16*262143 by decide]
  generalize 2^(42*(m+1))=d
  omega
theorem leadingRank (b : Bool) :
    2*lead b+2^28*ForwardLoom.Weights.inputBit b=2^28*gap := by cases b <;> decide

variable {N M m n : Nat} {b c : Bool}

theorem lowBump (h : N≤115+42*m) : 2^N∣bump m :=
  Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _

theorem lowLead (h : N≤31) : 2^N∣lead b := by
  cases b
  · exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _
  exact Nat.dvd_zero _

private theorem oddBump (m : Nat) : ¬2^(115+42*m+1)∣bump m := by
  rw [bump,Nat.pow_succ]
  intro h
  have a : 2∣262143 := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) h
  exact (by decide : ¬2∣262143) a

private theorem lower (h : m<n) (a : N%14=0) (e : bump m%2^N=bump n%2^N) :
    N<115+42*m := by
  by_cases l : N<115+42*m
  · exact l
  have g : 2^(115+42*m+1)∣2^N := Nat.pow_dvd_pow 2 (by omega)
  apply False.elim
  apply oddBump m
  apply Nat.dvd_of_mod_eq_zero
  rw [←Nat.mod_mod_of_dvd _ g,e,Nat.mod_mod_of_dvd _ g]
  exact Nat.mod_eq_zero_of_dvd (lowBump (by omega))

theorem bumpLift (a : N%14=0) (e : bump m%2^N=bump n%2^N) :
    bump m%2^(N+1)=bump n%2^(N+1) := by
  rcases Nat.lt_trichotomy m n with l|l|l
  · have g := lower l a e
    rw [Nat.mod_eq_zero_of_dvd (lowBump (by omega)),Nat.mod_eq_zero_of_dvd (lowBump (by omega))]
  · rw [l]
  have g := lower l a e.symm
  rw [Nat.mod_eq_zero_of_dvd (lowBump (by omega)),Nat.mod_eq_zero_of_dvd (lowBump (by omega))]

theorem leadRank (a : 32≤N)
    (e : (bump m+lead b)%2^N=(bump n+lead c)%2^N) : b=c := by
  have g : 2^32∣2^N := Nat.pow_dvd_pow 2 a
  have h (k : Nat) (z : Bool) : (bump k+lead z)%2^32=lead z%2^32 := by
    rw [←Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd (lowBump (by omega)),Nat.zero_add]
  have z := congrArg (·%2^32) e
  dsimp only at z
  rw [Nat.mod_mod_of_dvd _ g,Nat.mod_mod_of_dvd _ g,h,h] at z
  exact (by decide : ∀ x y,lead x%2^32=lead y%2^32 → x=y) _ _ z

end Rule30.SparseTag.Tuned
