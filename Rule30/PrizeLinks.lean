import Rule30.CenterWeight
import Rule30.PrizeDiscrepancy
import Rule30.PrizeLinear

/-!
Quantitative links between the three questions. Bounds on rises and
falls apply to intervals anywhere in the infinite center trace, even
ones that straddle the start of a periodic tail.
-/
namespace Rule30.Prize
open Center Discrepancy

def Nonperiodic := ¬ ∃ T p, 0 < p ∧ Repeats Counter.one 0 T p

def Balanced := Sublinear D

variable {T p : Nat}

/-- A sequential witness on the first 1,024 samples limits the sum
of the transient and any proposed period of the infinite column. -/
theorem period_budget (pos : 0 < p) (rep : Repeats Counter.one 0 T p) :
    1014 ≤ T+p := by
  apply PrizeLinear.center_states (x := PrizeLinear.center) _ (fun _ _ => rfl)
  refine ⟨T,T+p,by omega,by omega,?_⟩
  intro k
  unfold PrizeLinear.center
  rw [show T+p+k = T+k+p by omega, rep _ (by omega)]

theorem discrepancy_weight (s n : Nat) :
    D (s+n) - D s = (n : Int) - 2*(weight Counter.one 0 true s n : Int) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [← Nat.add_assoc, D_step, sign, weight]
    cases run Counter.one (s+n) 0 <;> simp <;> omega

private theorem increment (rep : Repeats Counter.one 0 T p) (s : Nat) (late : T ≤ s) :
    D (s+p) - D s = D (T+p) - D T := by
  rw [discrepancy_weight, discrepancy_weight, weight_period rep true late]

private theorem lip (s t : Nat) (st : s ≤ t) : (D t - D s).natAbs ≤ t-s := by
  have h := tail_bound s (t-s)
  rwa [Nat.add_sub_of_le st] at h

/-- If stepping ahead one period never decreases a function after T,
any drop can cost at most T before the tail, then at most half a period.
For a residual segment of length r the two bounds are r and p-r. -/
private theorem drop_bound {f : Nat → Int} (pos : 0 < p)
    (unit : ∀ s t : Nat, s ≤ t → (f t - f s).natAbs ≤ t-s)
    (up : ∀ t ≥ T, f t ≤ f (t+p)) (a b : Nat) (ab : a ≤ b) :
    f a - f b ≤ (T : Int) + ↑(p/2) := by
  have late (s t : Nat) (hs : T ≤ s) (st : s ≤ t) : f s - f t ≤ (↑(p/2) : Int) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases short : t ≤ s+p
      · have h := unit s t st
        have k := unit t (s+p) short
        have g := up s hs
        omega
      have h := ih (t-p) (by omega) (by omega)
      have k := up (t-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ t)] at k
      omega
  by_cases early : b ≤ T
  · have := unit a b ab
    omega
  have h := unit a (max a T) (by omega)
  have k := late (max a T) b (by omega) (by omega)
  omega

/-- Observing both an excess of ones on one interval and an excess
of zeros on another puts a lower bound on T + floor(p/2). -/
theorem excursions (pos : 0 < p) (rep : Repeats Counter.one 0 T p)
    (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) :
    min (D a - D b) (D d - D c) ≤ (T : Int) + ↑(p/2) := by
  by_cases up : D T ≤ D (T+p)
  · exact Int.le_trans (Int.min_le_left _ _) (drop_bound pos lip
      (fun t ht => by have := increment rep t ht; omega) a b ab)
  apply Int.le_trans (Int.min_le_right _ _)
  have h := drop_bound (f:=fun s => -D s) (T:=T) pos
    (fun s t st => by dsimp; have := lip s t st; omega)
    (fun t ht => by dsimp; have := increment rep t ht; omega) c d cd
  dsimp at h
  omega

theorem nonperiodic_of_excursions
    (both : ∀ k : Nat, ∃ a b c d, a ≤ b ∧ c ≤ d ∧
      (k : Int) ≤ D a - D b ∧ (k : Int) ≤ D d - D c) : Nonperiodic := by
  rintro ⟨T,p,pos,rep⟩
  obtain ⟨a,b,c,d,ab,cd,h,k⟩ := both (T+p+1)
  have := excursions pos rep a b c d ab cd
  omega

private theorem zero_step (bal : Balanced) (rep : Repeats Counter.one 0 T p) :
    D (T+p) = D T := by
  obtain ⟨N,control⟩ := bal (2*p+1)
  by_cases eq : D (T+p) = D T
  · exact eq
  have growth (j : Nat) : (j : Int) ≤ (D (T+j*p) - D T).natAbs := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have step := increment rep (T+j*p) (by omega)
      have dir (i : Nat) :
          (D T < D (T+p) → D T ≤ D (T+i*p)) ∧
          (D (T+p) < D T → D (T+i*p) ≤ D T) := by
        induction i with
        | zero => simp
        | succ i h =>
          rw [Nat.succ_mul, ← Nat.add_assoc]
          have := increment rep (T+i*p) (by omega)
          omega
      have := dir j
      omega
  have pos : 0 < p := by
    by_cases z : p = 0
    · simp [z] at eq
    omega
  let m := N+T+(D T).natAbs+1
  have mlarge : T+(D T).natAbs < m := by unfold m; omega
  have mm := Nat.le_mul_of_pos_right (2*m) pos
  have h := control (T+2*m*p) (by unfold m at *; omega)
  have g := growth (2*m)
  have lo : m ≤ (D (T+2*m*p)).natAbs := by omega
  have v := Nat.mul_le_mul_left (2*p+1) lo
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm p m, ← Nat.mul_assoc] at v
  omega

theorem balance_iff_period_count (pos : 0 < p) (rep : Repeats Counter.one 0 T p) :
    Balanced ↔ p = 2 * weight Counter.one 0 true T p := by
  have h := discrepancy_weight T p
  constructor
  · intro bal
    have := zero_step bal rep
    omega
  intro count k
  refine ⟨k*(T+p),?_⟩
  intro n hn
  have b (t : Nat) : (D t).natAbs ≤ T+p := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases early : t ≤ T+p
      · have e := lip 0 t (by omega)
        rw [show D 0 = 0 by rfl] at e
        omega
      have e := increment rep (t-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ t)] at e
      have := ih (t-p) (by omega)
      omega
  exact Nat.le_trans (Nat.mul_le_mul_left k (b n)) hn

end Rule30.Prize
