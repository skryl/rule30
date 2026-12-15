import Rule30.PrizeWindows
import Rule30.PrizeRigidity
import Rule30.PrizeDiscrepancy

/-!
Both orientations of a center color change occur at least logarithmically
often. An isolated fall cannot leave two adjacent columns blank for very
long. If a fall does start such a blank interval, it must belong to a
cluster of at least three changes. This lets us count the three together.
-/

namespace Rule30.Prize.Transitions
open Center Center.Windows Rigidity

variable {x : Row} {i : Int} {a b s p q n k : Nat} {v : Bool}

/-- Select the last instance of v in a nonempty finite interval. -/
private theorem last_before (hit : run x p i = v) (before : p < n) :
    ∃ q, p ≤ q ∧ q < n ∧ run x q i = v ∧
      ∀ t, q < t → t < n → run x t i = !v := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : run x n i = v
    · exact ⟨n,by omega,by omega,h,by intros;omega⟩
    have ne : p ≠ n := by intro eq;rw [eq] at hit;exact h hit
    obtain ⟨q,l,r,on,tail⟩ := ih (by omega)
    refine ⟨q,l,by omega,on,?_⟩
    intro t lo hi
    by_cases e : t=n
    · rw [e]
      cases v <;> cases f : run x n i <;> simp_all
    exact tail _ lo (by omega)

/-- Fourteen consecutive common zeros after a fall force a previous
high, a low and the falling high within twenty-three samples. -/
theorem cluster (old : 22 ≤ q) (hit : run x q i = true)
    (quiet : ∀ j ≤ 13, run x (q+1+j) i = false ∧ run x (q+1+j) (i+1) = false) :
    ∃ a b, q-22 ≤ a ∧ a < b ∧ b < q ∧ run x a i = true ∧ run x b i = false := by
  have recent : ∃ b, q-8 ≤ b ∧ b < q ∧ run x b i = false := by
    apply Classical.byContradiction
    intro none
    have covered : Covered x i (q+1) := by
      refine ⟨q-8,by omega,?_⟩
      intro j hj
      by_cases last : q-8+j=q
      · rwa [last]
      cases h : run x (q-8+j) i with
      | true => rfl
      | false => exact False.elim (none ⟨_,by omega,by omega,h⟩)
    have on := latch _ covered 1 (fun j hj => (quiet j (by omega)).1)
    rw [(quiet 1 (by omega)).2] at on
    exact Bool.false_ne_true on
  obtain ⟨r,l,rq,off⟩ := recent
  obtain ⟨b,low,high,stop,rest⟩ := last_before off rq
  have previous : ∃ a, b-14 ≤ a ∧ a < b ∧ run x a i = true := by
    apply Classical.byContradiction
    intro none
    have zeros : Holds x i (b-14) 15 false := by
      intro j hj
      by_cases last : b-14+j=b
      · rwa [last]
      cases h : run x (b-14+j) i with
      | false => rfl
      | true => exact False.elim (none ⟨_,by omega,by omega,h⟩)
    have ones : Holds x i (b-14+15) (q-b) true := by
      intro j hj
      by_cases last : b-14+15+j=q
      · rwa [last]
      exact rest _ (by omega) (by omega)
    have bad := after_pulse (by omega) (by omega) zeros ones
    rw [show b-14+15+(q-b)=q+1 by omega] at bad
    apply bad
    apply word_zero
    intro j hj
    exact Plan.ShortAlarm.blank (x:=run x (q+1)) (i:=i) 13
      (fun d hd => by rw [← run_add];exact quiet d hd) _ (by omega) (by omega)
  obtain ⟨a,lo,ab,on⟩ := previous
  exact ⟨a,b,by omega,ab,high,on,stop⟩

private theorem monotone (ord : a ≤ b) : changes x i a ≤ changes x i b := by
  induction b with
  | zero => simp [show a=0 by omega]
  | succ b ih =>
    by_cases eq : a=b+1
    · simp [eq]
    have h := ih (by omega)
    rw [changes_next]
    omega

private theorem progress (ord : a < b) (ne : run x a i ≠ run x b i) :
    changes x i a + 1 ≤ changes x i b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have m := monotone (x:=x) (i:=i) (show a ≤ b by omega)
    rw [changes_next]
    by_cases same : run x b i = run x (b+1) i
    · have lt : a < b := by
        by_cases eq : a=b
        · rw [eq] at ne; exact False.elim (ne same)
        omega
      have h := ih lt (by rwa [same])
      omega
    have flip : change x i b = true := by
      unfold change
      cases h : run x b i <;> cases g : run x (b+1) i <;> simp_all
    rw [flip,Bool.toNat_true]
    omega

/-- If there is no recent change, the last run is low, and the preceding
fall belongs to a three-change cluster. -/
theorem step_count (edge : Edge x i) (old : 8 ≤ s)
    (room : (s+40)*512 ≤ (n+40)*125) :
    ∃ m d : Nat, s ≤ m ∧ (d=1 ∨ d=3) ∧
      (n+40)*5^d ≤ (m+40)*8^d ∧ changes x i m + d ≤ changes x i n := by
  cases last : run x n i with
  | true =>
    obtain ⟨p,lo,hi,off⟩ := zero_by edge old
    obtain ⟨q,l,r,h,tail⟩ := last_before off (n:=n+1) (by omega)
    have nlow : q < n := by
      by_cases eq : q=n
      · rw [eq,last] at h;exact False.elim (Bool.false_ne_true h.symm)
      omega
    refine ⟨q,1,by omega,Or.inl rfl,?_,progress nlow (by rw [h,last];decide)⟩
    obtain ⟨t,left,right,hit⟩ := zero_by edge (s:=q+1) (by omega)
    by_cases within : t ≤ n
    · rw [tail t (by omega) (by omega)] at hit
      exact False.elim (Bool.false_ne_true hit.symm)
    change (n+40)*5 ≤ (q+40)*8
    omega
  | false =>
    obtain ⟨p,lo,hi,on⟩ := one_by edge (s:=s+22) (by omega)
    obtain ⟨q,l,r,h,tail⟩ := last_before on (n:=n+1) (by omega)
    have nlow : q < n := by
      by_cases eq : q=n
      · rw [eq,last] at h;exact False.elim (Bool.false_ne_true h)
      omega
    have final := progress (x:=x) (i:=i) nlow (by rw [h,last];decide)
    by_cases near : (n+40)*5 ≤ (q+40)*8
    · exact ⟨q,1,by omega,Or.inl rfl,near,final⟩
    have quiet (j : Nat) (hj : j ≤ 13) :
        run x (q+1+j) i = false ∧ run x (q+1+j) (i+1) = false := by
      refine ⟨tail _ (by omega) (by omega),?_⟩
      cases bit : run x (q+1+j) (i+1) with
      | false => rfl
      | true =>
        obtain ⟨t,left,right,hit⟩ := after_rise edge bit (by omega)
        rw [tail _ (by omega) (by omega)] at hit
        exact False.elim (Bool.false_ne_true hit)
    obtain ⟨a,b,al,ab,bq,first,second⟩ := cluster (by omega) h quiet
    refine ⟨a,3,by omega,Or.inr rfl,?_,?_⟩
    · obtain ⟨t,left,right,hit⟩ := one_by edge (s:=q+1) (by omega)
      by_cases within : t ≤ n
      · rw [tail t (by omega) (by omega)] at hit
        exact False.elim (Bool.false_ne_true hit)
      change (n+40)*125 ≤ (a+40)*512
      omega
    · have down := progress (x:=x) (i:=i) ab (by rw [first,second];decide)
      have up := progress (x:=x) (i:=i) bq (by rw [second,h];decide)
      omega

private theorem contract {m d : Nat} (room : (s+40)*8^k ≤ (n+40)*5^k)
    (le : d ≤ k) (bound : (n+40)*5^d ≤ (m+40)*8^d) :
    (s+40)*8^(k-d) ≤ (m+40)*5^(k-d) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 8) (n:=d))
  calc
    _ = (s+40)*8^k := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le]
    _ ≤ (n+40)*5^k := room
    _ = ((n+40)*5^d)*5^(k-d) := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le]
    _ ≤ ((m+40)*8^d)*5^(k-d) := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

/-- A logarithmic lower bound for the variation at the initial left edge
of an arbitrary seed. Scaling the shifted time by 8/5 costs one change,
with slack for at most two changes at the base of the induction. -/
theorem many (edge : Edge x i) (old : 8 ≤ s)
    (room : (s+40)*8^k ≤ (n+40)*5^k) :
    changes x i s + k ≤ changes x i n + 2 := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    have smaller (d : Nat) (le : d ≤ k) : (s+40)*8^d ≤ (n+40)*5^d := by
      have h := contract room (show k-d ≤ k by omega)
        (Nat.mul_le_mul_left (n+40) (Nat.pow_le_pow_left (by decide : 5 ≤ 8) _))
      rwa [show k-(k-d)=d by omega] at h
    by_cases small : k < 3
    · have h := smaller 0 (Nat.zero_le _)
      simp only [Nat.pow_zero,Nat.mul_one] at h
      have m := monotone (x:=x) (i:=i) (show s ≤ n by omega)
      omega
    obtain ⟨m,d,_,sizes,fit,add⟩ := step_count edge old (smaller 3 (by omega))
    have prior := ih (k-d) (by omega) (n:=m) (contract room (by omega) fit)
    omega

private def initial (n : Nat) :=
  tally (fun t => Counter.read t t ^^ Counter.read (t+1) (t+1)) n

private theorem initial_eq (n : Nat) : changes Counter.one 0 n = initial n := by
  have eq : change Counter.one 0 =
      (fun t => Counter.read t t ^^ Counter.read (t+1) (t+1)) := by
    funext t
    rw [change,Counter.read_eq,Counter.read_eq]
    simp [Carrier.ray]
  rw [changes,eq]
  rfl

/-- Count occurrences of the transition v → !v in the first n updates. -/
def crossings (x : Row) (i : Int) (v : Bool) (n : Nat) :=
  tally (fun t => decide (run x t i = v) && change x i t) n

theorem orientations (x : Row) (i : Int) (n : Nat) :
    changes x i n = crossings x i true n + crossings x i false n ∧
    crossings x i true n + (run x n i).toNat = crossings x i false n + (x i).toNat := by
  induction n with
  | zero => simp [changes,crossings,tally,run]
  | succ n ih =>
    rw [changes_next]
    simp only [crossings,tally,change] at *
    cases h : run x n i <;> cases u : run x (n+1) i <;> simp [h,u] at * <;> omega

/-- At least four changes plus one per geometric scale in N updates. -/
theorem center_changes {N : Nat} (room : 8*8^k ≤ N*5^k) :
    4+k ≤ changes Counter.one 0 N := by
  have base : initial 8=4 ∧ initial 13=6 ∧ initial 20=11 := by decide +kernel
  by_cases early : k < 5
  · have h8 := monotone (x:=Counter.one) (i:=0) (b:=N) (a:=8)
    have h13 := monotone (x:=Counter.one) (i:=0) (b:=N) (a:=13)
    have h20 := monotone (x:=Counter.one) (i:=0) (b:=N) (a:=20)
    rw [initial_eq 8,base.1] at h8
    rw [initial_eq 13,base.2.1] at h13
    rw [initial_eq 20,base.2.2] at h20
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      simp at room <;> omega
  have fit : (20+40)*8^(k-5) ≤ (N+40)*5^(k-5) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 5^5)
    calc
      _ = ((20+40)*5^5)*8^(k-5) := by ac_rfl
      _ ≤ (8*8^5)*8^(k-5) := Nat.mul_le_mul_right _ (by decide)
      _ = 8*8^k := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega : 5 ≤ k)]
      _ ≤ N*5^k := room
      _ ≤ (N+40)*5^k := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [Nat.mul_assoc (N+40) (5^(k-5)),← Nat.pow_add,
                    Nat.sub_add_cancel (by omega : 5 ≤ k)]
  have result := many single (by decide : 8 ≤ 20) fit
  rw [initial_eq 20,base.2.2] at result
  omega

/-- The first N samples, indexed 0 through N−1, have at least k+3
changes in total, including at least ⌊(k+3)/2⌋ rises and ⌊(k+4)/2⌋ falls. -/
theorem center_crossings {N : Nat} (room : 8*8^k ≤ N*5^k) :
    3+k ≤ changes Counter.one 0 (N-1) ∧
    (3+k)/2 ≤ crossings Counter.one 0 false (N-1) ∧
    (4+k)/2 ≤ crossings Counter.one 0 true (N-1) := by
  have h := center_changes room
  have pos : 0 < N := by
    by_cases z : N=0
    · rw [z,Nat.zero_mul] at room
      have hp := Nat.pow_pos (n:=k) (by decide : 0 < 8)
      omega
    omega
  have last := changes_next Counter.one 0 (N-1)
  rw [Nat.sub_add_cancel pos] at last
  have cost : (change Counter.one 0 (N-1)).toNat ≤ 1 := by cases change _ _ _ <;> decide
  obtain ⟨eq,diff⟩ := orientations Counter.one 0 (N-1)
  rw [show Counter.one 0 = true by decide,Bool.toNat_true] at diff
  cases hit : run Counter.one (N-1) 0 <;> rw [hit] at diff <;>
    simp only [Bool.toNat_true,Bool.toNat_false] at diff <;> omega

end Rule30.Prize.Transitions

/-! Compare lag counts by sharing one endpoint. Repeated subtraction
then bounds the mismatch count at the gcd of any two positive lags. -/
namespace Rule30.Prize.Transitions
open Discrepancy Rigidity

variable {d e n k : Nat}

private def miss (d t : Nat) : Int :=
  if run Counter.one (t+d) 0 = run Counter.one t 0 then 0 else 1

private theorem miss_nonneg (d t : Nat) : 0 ≤ miss d t := by
  unfold miss
  split <;> decide

theorem mismatches_nonneg (n d : Nat) : 0 ≤ mismatches n d := by
  change 0 ≤ total (miss d) (n-d)
  generalize n-d = t
  induction t with
  | zero => exact Int.le_refl _
  | succ t ih => rw [total];exact Int.add_nonneg ih (miss_nonneg d t)

theorem mismatches_mono {a b : Nat} (d : Nat) (le : a ≤ b) :
    mismatches a d ≤ mismatches b d := by
  change total (miss d) (a-d) ≤ total (miss d) (b-d)
  have ord : a-d ≤ b-d := by omega
  generalize b-d = t at ord ⊢
  induction t with
  | zero => simp [show a-d=0 by omega]
  | succ t ih =>
    by_cases eq : a-d=t+1
    · simp [eq]
    have h := ih (by omega)
    have pos := miss_nonneg d t
    rw [total]
    omega

/-- Lag-one mismatches are exactly the changes between the n samples. -/
theorem lag_one (n : Nat) :
    mismatches n 1 = (changes Counter.one 0 (n-1) : Int) := by
  change total (miss 1) (n-1) = _
  generalize n-1 = t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [total,changes_next,ih,Int.natCast_add,miss,Rigidity.change]
    cases run Counter.one t 0 <;> cases run Counter.one (t+1) 0 <;> simp

private theorem three (a b c : Bool) :
    (if b=a then (0 : Int) else 1) ≤
      (if c=b then (0 : Int) else 1) + (if c=a then (0 : Int) else 1) ∧
    (if c=b then (0 : Int) else 1) + (if c=a then (0 : Int) else 1) +
      (if b=a then (0 : Int) else 1) ≤ 2 := by
  decide +revert

private theorem compare_sums (d g n : Nat) :
    total (miss g) n + total (miss d) g ≤
        total (miss d) (g+n) + total (miss (g+d)) n ∧
    total (miss d) (g+n) + total (miss (g+d)) n + total (miss g) n ≤
        2*(n : Int) + total (miss d) g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have point : miss g n ≤ miss d (g+n) + miss (g+d) n ∧
        miss d (g+n) + miss (g+d) n + miss g n ≤ 2 := by
      simp only [miss,Nat.add_comm g n,Nat.add_assoc n g d]
      exact three _ _ _
    rw [show g+(n+1)=g+n+1 by omega]
    simp only [total]
    omega

/-- Triangle inequalities with an exact boundary term. For every
t < n−e, compare sites t and t+e−d through their common endpoint t+e. -/
theorem lag_triangle (ord : d ≤ e) (fits : e ≤ n) :
    mismatches (n-d) (e-d) + mismatches e d ≤ mismatches n d + mismatches n e ∧
    mismatches n d + mismatches n e + mismatches (n-d) (e-d) ≤
      2*((n-e : Nat) : Int) + mismatches e d := by
  have h := compare_sums d (e-d) (n-e)
  rw [show e-d+(n-e)=n-d by omega, Nat.sub_add_cancel ord] at h
  have len : n-d-(e-d) = n-e := by omega
  unfold mismatches
  rw [len]
  exact h

/-- The same estimate as a bound on the sum of two autocorrelations,
subtracting the prefix that is present only in the shorter lag. -/
theorem lag_correlation (ord : d ≤ e) (fits : e ≤ n) :
    ((correlation n d + correlation n e - correlation e d).natAbs : Int) +
      2*mismatches (n-d) (e-d) ≤ 2*((n-e : Nat) : Int) := by
  have h := lag_triangle ord fits
  rw [correlation_mismatches,correlation_mismatches,correlation_mismatches]
  omega

/-- Two adjacent lags cannot both agree with their shifts on all but a
bounded number of samples. -/
theorem adjacent_lags (room : 8*8^k ≤ (n-d)*5^k) :
    (3+k : Nat) + mismatches (d+1) d ≤ mismatches n d + mismatches n (d+1) := by
  have fits : d+1 ≤ n := by
    by_cases h : n ≤ d
    · rw [Nat.sub_eq_zero_of_le h,Nat.zero_mul] at room
      have hp := Nat.pow_pos (n:=k) (by decide : 0 < 8)
      omega
    omega
  have h := (lag_triangle (e:=d+1) (Nat.le_succ d) fits).1
  rw [show d+1-d=1 by omega,lag_one] at h
  have m := (center_crossings room).1
  omega

private theorem lag_reduction (n : Nat) (ord : d ≤ e) :
    mismatches (n-d) (e-d) ≤ mismatches n d + mismatches n e := by
  by_cases fits : e ≤ n
  · have h := (lag_triangle ord fits).1
    have nonneg := mismatches_nonneg e d
    omega
  have blank : mismatches (n-d) (e-d) = 0 := by
    rw [mismatches,show n-d-(e-d)=0 by omega,total]
  rw [blank]
  exact Int.add_nonneg (mismatches_nonneg ..) (mismatches_nonneg ..)

/-- During subtraction, remove d from the larger lag and the sample
length together. The final prefix length is symmetric in the two lags. -/
private def Bound (n d e : Nat) : Prop :=
  let g := Nat.gcd d e
  (g : Int) * mismatches (n+2*g-(d+e)) g ≤
    (e : Int) * mismatches n d + (d : Int) * mismatches n e

private theorem Bound.swap (h : Bound n d e) : Bound n e d := by
  unfold Bound at *
  rw [Nat.gcd_comm e d]
  simpa only [Nat.add_comm e d,Int.add_comm ((d : Int) * mismatches n e)] using h

private theorem Bound.lift (pos : 0 < d) (lt : d < e) (prev : Bound (n-d) d (e-d)) : Bound n d e := by
  have gcd : Nat.gcd d (e-d) = Nat.gcd d e := by
    rw [← Nat.gcd_add_self_right, Nat.sub_add_cancel (by omega : d ≤ e)]
  have small := Nat.gcd_le_right (m:=d) (e-d) (by omega : 0 < e-d)
  rw [gcd] at small
  have left := Nat.gcd_le_left e pos
  unfold Bound at *
  simp only [gcd] at prev
  rw [show n-d+2*Nat.gcd d e-(d+(e-d))=n+2*Nat.gcd d e-(d+e) by omega] at prev
  apply Int.le_trans prev
  have one := Int.mul_le_mul_of_nonneg_left
    (mismatches_mono d (show n-d ≤ n by omega)) (Int.ofNat_nonneg (e-d))
  have two := Int.mul_le_mul_of_nonneg_left
    (lag_reduction n (show d ≤ e by omega)) (Int.ofNat_nonneg d)
  have sum := Int.add_le_add one two
  rw [Int.mul_add,← Int.add_assoc,← Int.add_mul,← Int.natCast_add,
      Nat.sub_add_cancel (by omega : d ≤ e)] at sum
  exact sum

/-- A quantitative Euclidean algorithm for two approximate periods.
No hypothesis of periodicity, exact or eventual, is required. -/
theorem gcd_lags (n : Nat) (hd : 0 < d) (he : 0 < e) :
    let g := Nat.gcd d e
    (g : Int) * mismatches (n+2*g-(d+e)) g ≤
      (e : Int) * mismatches n d + (d : Int) * mismatches n e := by
  suffices all : ∀ t u v N : Nat, u+v=t → 0 < u → 0 < v → Bound N u v from
    all (d+e) d e n rfl hd he
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro u v N sum up vp
    rcases Nat.lt_trichotomy u v with less|eq|more
    · exact Bound.lift up less (ih (u+(v-u)) (by omega) _ _ _ rfl up (by omega))
    · subst v
      unfold Bound
      simp only [Nat.gcd_self,show N+2*u-(u+u)=N by omega]
      exact Int.le_add_of_nonneg_right
        (Int.mul_nonneg (Int.ofNat_nonneg _) (mismatches_nonneg ..))
    · exact Bound.swap (Bound.lift vp more (ih (v+(u-v)) (by omega) _ _ _ rfl vp (by omega)))

/-- For any fixed coprime positive lags, at least one mismatch count
grows at least logarithmically along each prefix scale. -/
theorem coprime_lags (hd : 0 < d) (he : 0 < e) (coprime : Nat.gcd d e = 1)
    (room : 8*8^k ≤ (n+2-(d+e))*5^k) :
    ((3+k : Nat) : Int) ≤ (e : Int)*mismatches n d + (d : Int)*mismatches n e := by
  have h := gcd_lags n hd he
  simp only [coprime,Nat.mul_one,Int.natCast_one,Int.one_mul,lag_one] at h
  have changes := (center_crossings room).1
  omega

end Rule30.Prize.Transitions
