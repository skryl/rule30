import Rule30.PrizeWindows
import Rule30.PrizeRigidity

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
