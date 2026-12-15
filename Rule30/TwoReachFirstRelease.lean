import Rule30.TwoReachFirstScript

/-!
Release number D=(h+1)·stride(m) carries the question of a first
halt at time h for every entry label in dimension m. Larger dimensions
get less frequent slots. The weight is fixed before reading any pins.
-/
namespace Rule30.Two.Reach.First.Global

def gateCost (n : Nat) := 4*unit n
def coefficient (n : Nat) := (n+1)*Pool.choices n^(n+1)*gateCost n
def stride (n : Nat) := 2^(n+1)*(coefficient n+1)
def seen (d n : Nat) := d/stride n
def release (n h : Nat) := (h+1)*stride n
def due (t n : Nat) := decide (seen t n<seen (t+1) n)

theorem above (n : Nat) : n<stride n := by
  have u : n<2^(n+1) := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  exact Nat.lt_of_lt_of_le u (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem positive (n : Nat) : 0<stride n := Nat.lt_of_le_of_lt (Nat.zero_le _) (above n)

theorem interval (d n : Nat) : seen d n*stride n≤d ∧ d<release n (seen d n) :=
  ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul (positive n)).mp (Nat.lt_succ_self _)⟩

theorem on_time (t n : Nat) :
    due t n=true ↔ t+1=release n (seen t n) := by
  rw [due,decide_eq_true_eq]
  change seen t n+1≤(t+1)/stride n ↔ _
  rw [Nat.le_div_iff_mul_le (positive n)]
  have e := (interval t n).2
  unfold seen release at *
  omega

theorem unique_time {t n h : Nat} (e : t+1=release n h) :
    seen t n=h ∧ due t n=true ∧ n≤t := by
  have p := positive n
  have z := above n
  unfold release at e
  have f : seen t n=h := by
    unfold seen
    apply Nat.div_eq_of_lt_le
    · rw [Nat.succ_mul] at e
      omega
    omega
  refine ⟨f,(on_time t n).mpr (by rw [f];exact e),?_⟩
  rw [Nat.succ_mul] at e
  omega

theorem seen_step (t n : Nat) :
    seen (t+1) n=if due t n then seen t n+1 else seen t n := by
  by_cases e : due t n=true
  · rw [if_pos e,seen,(on_time _ _).mp e,release,Nat.mul_div_cancel _ (positive _)]
  rw [if_neg e]
  have g := (interval t n).1
  have l : seen t n≤seen (t+1) n :=
    (Nat.le_div_iff_mul_le (positive n)).mpr (by omega)
  unfold due at e
  rw [decide_eq_true_eq] at e
  omega

end Rule30.Two.Reach.First.Global
