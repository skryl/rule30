import Rule30.PrizeConeGrowth
import Rule30.PrizeDiscrepancy
import Rule30.PrizeTapWindows

/-!
The OR gates on the paths ending at the fixed center.

Each path follows the left input of Rule 30 towards the center. The
number of active OR gates has the parity used in PrizeDiscrepancy.
Every sufficiently long path passes arbitrarily many high tap flanks.
Over paths ending between S and 4S, the total number of active gates
has a power lower bound, separately for either choice of anchor 3 or 8.

These count statements precede reduction modulo two. No cancellation
between the two parities is assumed or deduced here.
-/

namespace Rule30.Prize.PathMass
open Counter Cone

/-- One OR on a diagonal beginning at moving index r and time s. -/
def gate (r s u : Nat) :=
  (read (s+u) (r+2*u+1) || read (s+u) (r+2*u+2)).toNat

/-- Active ORs on the path ending at the center at tick r+2j. -/
def mass (r j : Nat) := sum (gate r (r+j)) j

theorem mod_two (r j : Nat) : mass r j % 2 = (Discrepancy.parity r j).toNat := by
  have general (s n : Nat) :
      sum (gate r s) n % 2 = (Discrepancy.path r s n).toNat := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum,Nat.add_mod,ih,Discrepancy.path,gate]
      cases Discrepancy.path r s n <;>
        cases read (s+n) (r+2*n+1) <;> cases read (s+n) (r+2*n+2) <;> decide
  exact general _ _

variable {r s t j i k m n : Nat}

theorem grow (f : Nat → Nat) (le : m ≤ n) : sum f m ≤ sum f n := by
  apply sub_sum (r:=0) (by omega)
  intro u _
  rw [Nat.zero_add]
  exact Nat.le_refl _

theorem index (i : Nat) : i < tap i := by
  induction i with
  | zero => exact (clock 0).pos
  | succ i ih =>
    have lt : tap i < tap (i+1) := increasing (Nat.lt_succ_self i)
    omega

private theorem post (first : r ≤ tap i) (late : TapWindows.live (2^i) (tap i) ≤ s) :
    gate r s ((tap i-r)/2) = 1 := by
  let u := (tap i-r)/2
  have flank := TapWindows.permanent (clock i) (t:=s+u) (by omega)
  change gate r s u = 1
  rw [gate,read_eq,read_eq]
  rcases show (↑(r+2*u+1) : Int) = tap i+1 ∨
      (↑(r+2*u+2) : Int) = tap i+1 by unfold u;omega with eq|eq <;> simp [eq,flank]

theorem live_le (le : i ≤ k) :
    TapWindows.live (2^i) (tap i) ≤ TapWindows.live (2^k) (tap k) := by
  have h := ready_mono le
  unfold ready at h
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
  unfold TapWindows.live
  omega

/-- Each tap supplies a distinct active gate. The result applies even
when the path begins at an index other than a tap. -/
theorem from_taps (first : r ≤ tap i)
    (late : TapWindows.live (2^(i+n)) (tap (i+n)) ≤ r+j) : n+1 ≤ mass r j := by
  let u (a : Nat) := (tap a-r)/2
  have start (a : Nat) : r ≤ tap (i+a) := by
    by_cases z : a = 0
    · simpa [z] using first
    exact Nat.le_trans first (Nat.le_of_lt (increasing (by omega)))
  have on_ (a : Nat) (ha : a ≤ n) : gate r (r+j) (u (i+a)) = 1 :=
    post (start a) (Nat.le_trans (live_le (by omega)) late)
  have part (a : Nat) (ha : a ≤ n) :
      a+1 ≤ sum (gate r (r+j)) (u (i+a)+1) := by
    induction a with
    | zero =>
      rw [sum,on_ 0 ha]
      omega
    | succ a ih =>
      have gap := TapWindows.spacing (clock (i+a)) (clock (i+(a+1))) (increasing (by omega))
      have := start a
      rw [sum,on_ (a+1) ha]
      apply Nat.add_le_add_right
      apply Nat.le_trans (ih (by omega))
      apply grow
      unfold u
      omega
  apply Nat.le_trans (part n (Nat.le_refl _))
  apply grow
  have pos := (clock (i+n)).pos
  have := start n
  have wide := Nat.le_mul_of_pos_right (tap (i+n)-1) (Nat.two_pow_pos (i+n))
  have pow := Nat.two_pow_pos (i+n)
  unfold TapWindows.live at late
  unfold u
  omega

theorem unbounded (r m : Nat) : ∃ J, ∀ j ≥ J, m ≤ mass r j := by
  refine ⟨TapWindows.live (2^(r+m)) (tap (r+m)),fun j hj => ?_⟩
  exact Nat.le_trans (Nat.le_succ m) (from_taps (Nat.le_of_lt (index r)) (by omega))


variable {A B T u v : Nat} {z : Int}

/-- Total mass of paths from the given moving index, selected by
the inclusive interval of their arrival times at column zero. -/
def batch (r A B : Nat) :=
  sum (fun j => if A ≤ r+2*j ∧ r+2*j ≤ B then mass r j else 0) (B+1)

private def atTick (r A B t j : Nat) :=
  if A ≤ r+2*j ∧ r+2*j ≤ B ∧ r+j ≤ t ∧ t < r+2*j then
    gate r (r+j) (t-(r+j))
  else 0

private theorem add (f g : Nat → Nat) (n : Nat) :
    sum (fun t => f t + g t) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih];omega

private theorem swap (f : Nat → Nat → Nat) (m n : Nat) :
    sum (fun t => sum (f t) n) m = sum (fun j => sum (fun t => f t j) m) n := by
  induction m with
  | zero =>
    simp only [sum]
    induction n with
    | zero => rfl
    | succ n ih => rw [sum,← ih]
  | succ m ih =>
    rw [sum,ih]
    simp only [sum,add]

private theorem double (f : Nat → Nat) (n : Nat) :
    sum (fun j => f (j/2)) (2*n) = 2*sum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,sum,sum,show (2*n+1)/2=n by omega,show 2*n/2=n by omega,ih,sum]
    omega

private theorem prepend (f : Nat → Nat) (n : Nat) :
    sum f (n+1) = f 0 + sum (fun j => f (j+1)) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,sum,Nat.add_assoc]

private theorem reverse (f : Nat → Nat) (n : Nat) :
    sum (fun b => f (n-b)) (n+1) = sum f (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prepend]
    conv => rhs;rw [sum]
    simp only [Nat.sub_zero,Nat.add_sub_add_right,ih,Nat.add_comm]

private theorem by_path (r A B j n : Nat) :
    sum (fun t => atTick r A B t j) n ≤
      if A ≤ r+2*j ∧ r+2*j ≤ B then mass r j else 0 := by
  have step (m : Nat) : sum (fun t => atTick r A B t j) m ≤
      if A ≤ r+2*j ∧ r+2*j ≤ B then sum (gate r (r+j)) (min j (m-(r+j))) else 0 := by
    induction m with
    | zero => rw [sum];exact Nat.zero_le _
    | succ m ih =>
      rw [sum,atTick]
      split
      · rename_i span
        have time := And.intro span.1 span.2.1
        rw [if_pos time] at ih ⊢
        rw [show min j (m+1-(r+j))=min j (m-(r+j))+1 by omega,sum,
          show min j (m-(r+j))=m-(r+j) by omega] at *
        omega
      · rename_i no
        by_cases h : A ≤ r+2*j ∧ r+2*j ≤ B
        · rw [if_pos h] at ih ⊢
          apply Nat.le_trans ih
          apply grow
          omega
        rw [if_neg h] at ih ⊢
        exact ih
  apply Nat.le_trans (step n)
  split
  · exact grow _ (Nat.min_le_left _ _)
  exact Nat.le_refl _

private theorem by_tick (r A B n : Nat) :
    sum (fun t => sum (atTick r A B t) (B+1)) n ≤ batch r A B := by
  rw [swap]
  apply sub_sum (r:=0) (by omega)
  intro j _
  rw [Nat.zero_add]
  exact by_path _ _ _ _ _


private theorem site (time : A ≤ r+2*j) (end_ : r+2*j ≤ B) (start : r+j ≤ t)
    (more : t < r+2*j) (where_ : (↑(r+2*j) : Int) = ↑t-z+1 ∨ ↑(r+2*j) = ↑t-z+2) :
    high one t z ≤ atTick r A B t j := by
  rw [atTick,if_pos ⟨time,end_,start,more⟩,gate,Nat.add_sub_of_le start,read_eq,read_eq]
  unfold Carrier.ray high
  rcases where_ with left|right
  · rw [show ↑(r+2*(t-(r+j))+1)-↑t=z by omega]
    cases run one t z <;> simp
  · rw [show ↑(r+2*(t-(r+j))+2)-↑t=z by omega]
    cases run one t z <;> simp

/-- Read a row backwards through the arriving path indices. An active
OR gate covers at most two highs, one for each of its arguments. -/
private theorem row (left : z+v ≤ 1) (late : (r:Int) ≤ t+z-2)
    (lo : A ≤ t) (hi : (t:Int)-z+2 ≤ B) :
    sum (fun b : Nat => high one t (z+b)) v ≤ 2*sum (atTick r A B t) (B+1) := by
  by_cases empty : v=0
  · rw [empty,sum];omega
  rw [← reverse,← double]
  let l := (2*(B:Int)+r+z-t-1).toNat
  have eq : (l : Int)=2*(B:Int)+r+z-t-1 := by unfold l;omega
  apply sub_sum (r:=l) (by omega)
  intro b hb
  let j := B-(l+b)/2
  have where_ : (↑(r+2*j) : Int) = ↑t-(z+b)+1 ∨ ↑(r+2*j) = ↑t-(z+b)+2 := by
    unfold j
    omega
  exact site (by omega) (by omega) (by omega) (by omega) where_

/-- Any rectangle entirely covered by these center-bound paths can be
charged to their active gates with multiplicity at most two. -/
theorem rectangle (left : z+v ≤ 1) (late : (r:Int) ≤ T+z-2)
    (lo : A ≤ T) (hi : (T:Int)+u-z+1 ≤ B) :
    box (high one) T z u v ≤ 2*batch r A B := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2 (by_tick r A B (T+u)))
  rw [show 2*sum (fun t => sum (atTick r A B t) (B+1)) (T+u) =
      sum (fun t => 2*sum (atTick r A B t) (B+1)) (T+u) by
    simp only [Nat.two_mul,add]]
  apply sub_sum (r:=T) (Nat.le_refl _)
  intro a ha
  exact row left (by omega) (by omega) (by omega)


variable {S q : Nat}

/-- The bound applies to any anchor r sufficiently far left at these
times. In particular r can be 3 or 8 when S ≥ 35q. -/
theorem batch_lower (size : q=2^k) (large : 26*q+r+1 ≤ S) :
    4*17^k ≤ 3*6^k * batch r S (4*S) := by
  have pos : 0 < q := by rw [size];exact Nat.two_pow_pos k
  obtain ⟨t,lo,hi,on_⟩ := Center.Windows.one_by (Center.single.after (14*q))
    (s:=S-12*q) (by omega)
  let T := 12*q+t
  have apex : run one (T+2*q) (0-↑(14*q)) = true := by
    rw [show T+2*q=14*q+t by unfold T;omega,run_add]
    exact on_
  have h := Growth.around_high size apex
  have limit := rectangle (r:=r) (A:=S) (B:=4*S) (z:=0-↑(14*q)-12*q+1)
    (T:=T) (u:=4*q) (v:=26*q) (by omega) (by unfold T;omega)
    (by unfold T;omega) (by unfold T;omega)
  have result := Nat.le_trans h (Nat.mul_le_mul_left (3*6^k) limit)
  rw [Nat.mul_left_comm _ 2] at result
  omega

/-- Separate bounds for the two path families used by the
eight-tick discrepancy identity. -/
theorem anchors (size : q=2^k) (large : 35*q ≤ S) :
    4*17^k ≤ 3*6^k * batch 3 S (4*S) ∧
    4*17^k ≤ 3*6^k * batch 8 S (4*S) := by
  have pos : 0 < q := by rw [size];exact Nat.two_pow_pos k
  exact ⟨batch_lower size (by omega),batch_lower size (by omega)⟩


/-- Number of arriving paths carrying at least m active ORs each. -/
def many (r A B m : Nat) :=
  sum (fun j => if A ≤ r+2*j ∧ r+2*j ≤ B ∧ m ≤ mass r j then 1 else 0) (B+1)

private theorem upper (r A B m : Nat) :
    batch r A B ≤ (B+1)*(m+many r A B m) := by
  have small (j : Nat) : mass r j ≤ j := by
    have h (u : Nat) : sum (gate r (r+j)) u ≤ u := by
      induction u with
      | zero => exact Nat.le_refl _
      | succ u ih =>
        rw [sum]
        exact Nat.add_le_add ih (Bool.toNat_le _)
    exact h j
  let w := fun j => if A ≤ r+2*j ∧ r+2*j ≤ B then mass r j else 0
  let big := fun j => if A ≤ r+2*j ∧ r+2*j ≤ B ∧ m ≤ mass r j then 1 else 0
  have step (j : Nat) : w j ≤ m+(B+1)*big j := by
    have := small j
    unfold w big
    split <;> split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
  have part (n : Nat) : sum w n ≤ n*m + (B+1)*sum big n := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      rw [sum,sum,Nat.succ_mul,Nat.mul_add]
      have := step n
      omega
  rw [Nat.mul_add]
  exact part _

/-- A batch with sufficiently many active gates has at least m distinct
paths that each carry at least m active gates. -/
theorem many_lower (size : q=2^k) (large : 26*q+r+1 ≤ S)
    (threshold : 3*6^k * ((4*S+1)*m) ≤ 2*17^k) :
    m ≤ many r S (4*S) m := by
  have lower := batch_lower size large
  have total := Nat.le_trans lower (Nat.mul_le_mul_left _ (upper r S (4*S) m))
  apply Nat.le_of_not_lt
  intro few
  have lt := Nat.mul_lt_mul_of_pos_left few (by omega : 0 < 4*S+1)
  have strict := Nat.mul_lt_mul_of_pos_left lt
    (Nat.mul_pos (show 0 < 3 by decide) (Nat.pow_pos (by decide : 0 < 6) (n:=k)))
  rw [Nat.mul_add (4*S+1),Nat.mul_add (3*6^k)] at total
  omega

/-- For dyadic q between S/70 and S/35 one can take m of order √S.
The preceding theorem gives a slightly higher exponent. -/
theorem many_square (size : q=2^k) (large : 26*q+r+1 ≤ S)
    (small : S < 70*q) (enough : (420*m)*(420*m) ≤ q) :
    m ≤ many r S (4*S) m := by
  apply many_lower size large
  have h : 3*((4*S+1)*m) ≤ 2*(q*(420*m)) := by
    have := Nat.mul_le_mul_right m (show 4*S+1 ≤ 280*q by omega)
    rw [Nat.mul_assoc 280] at this
    rw [Nat.mul_left_comm q 420]
    omega
  have sq : (q*(420*m))*(q*(420*m)) ≤ 8^k := by
    rw [Nat.mul_mul_mul_comm]
    have cube : q*q*q = 8^k := by rw [size,← Nat.mul_pow,← Nat.mul_pow]
    rw [← cube]
    exact Nat.mul_le_mul_left _ enough
  have cmp : 6^k * (q*(420*m)) ≤ 17^k := by
    have both : (6^k * (q*(420*m)))*(6^k * (q*(420*m))) ≤ 17^k*17^k := by
      rw [Nat.mul_mul_mul_comm,Nat.mul_comm (6^k*6^k)]
      exact Nat.le_trans (Nat.mul_le_mul_right _ sq) Growth.power_bound
    exact Nat.le_of_not_lt fun gt => Nat.not_lt_of_ge both (Nat.mul_lt_mul_of_lt_of_lt gt gt)
  rw [Nat.mul_comm 3,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ cmp

end Rule30.Prize.PathMass
