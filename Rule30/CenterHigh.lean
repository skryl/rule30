import Rule30.CenterWeight

namespace Rule30.Center
open Burst

variable {x : Row} {i a : Int} {b t s m n p h T : Nat}

private theorem first_true (hit : run x t i = true) (late : s ≤ t) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ run x u i = true ∧
        ∀ j, s ≤ j → j < u → run x j i = false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : ∃ j, s ≤ j ∧ j < t ∧ run x j i = true
    · obtain ⟨j,lo,hi,on⟩ := early
      obtain ⟨u,hu,hu',rest⟩ := ih j hi on lo
      exact ⟨u,hu,by omega,rest⟩
    refine ⟨t,late,by omega,hit,?_⟩
    intro j lo hi
    cases e : run x j i with
    | false => rfl
    | true => exact False.elim (early ⟨j,lo,hi,e⟩)

private theorem last_true (hit : run x b i = true) (late : b ≤ t) :
    ∃ u, b ≤ u ∧ u ≤ t ∧ run x u i = true ∧
        ∀ j, u < j → j ≤ t → run x j i = false := by
  induction t with
  | zero => exact ⟨b,by omega,late,hit,by intros;omega⟩
  | succ t ih =>
    by_cases eq : b=t+1
    · exact ⟨b,by omega,late,hit,by intros;omega⟩
    cases e : run x (t+1) i with
    | true => exact ⟨t+1,late,by omega,e,by intros;omega⟩
    | false =>
      obtain ⟨u,lo,hi,on,tail⟩ := ih (by omega)
      refine ⟨u,lo,by omega,on,?_⟩
      intro j l r
      by_cases same : j=t+1
      · rwa [same]
      exact tail _ l (by omega)

private def Spaced (x : Row) (i : Int) (T m h : Nat) :=
  ∀ u v, T ≤ u → run x u i = true → run x v i = true → u+m ≤ v → u+m+h ≤ v

private theorem starter (gap : Spaced x i T m h) (pos : 0 < m)
    (on : run x t i = true) (late : T+m+h ≤ t) :
    ∃ v, T+h ≤ v ∧ v ≤ t ∧ t < v+m ∧ run x v i = true ∧
      ∀ u, v-h ≤ u → u < v → run x u i = false := by
  obtain ⟨v,lo,hi,high,first⟩ := first_true (s:=t+1-m) on (by omega)
  refine ⟨v,by omega,hi,by omega,high,?_⟩
  intro u l r
  by_cases inside : t+1-m ≤ u
  · exact first u inside r
  cases e : run x u i with
  | false => rfl
  | true =>
    have := gap u t (by omega) e on (by omega)
    omega

private theorem ready_after (pos : 0 < m) (long : separation m ≤ h)
    (left : h ≤ s) (right : s+m+h ≤ t)
    (before : ∀ j, s-h ≤ j → j < s → run x j i = false)
    (rise : run x s i = true)
    (after : ∀ j, s+m ≤ j → j < t → run x j i = false) :
    Wall (run x t) i m := by
  have high := latched (x:=run x (s-h)) (i:=i) pos long (by
    intro u hu
    rw [← run_add]
    exact before _ (by omega) (by omega))
    (by rw [← run_add,Nat.sub_add_cancel left,rise])
    (by
      intro u lo hi
      rw [← run_add]
      exact after _ (by omega) (by omega))
  rw [← run_add,show s-h+(h+m+width m)=s+m+width m by omega] at high
  unfold separation at long
  rw [show t=t-pad m+pad m by omega,run_add]
  apply build
  · intro j hj
    rw [← run_add]
    exact after _ (by omega) (by omega)
  · exact stays high (by omega) (fun u hu hv => after _ (by omega) (by omega))

private theorem no_spaced (edge : Edge x a) (hp : 0 < p)
    (rep : Repeats x i T p) (pos : 0 < m) (long : separation m ≤ h)
    (gap : Spaced x i T m h) : False := by
  obtain ⟨b,lateB,onB⟩ := later_high edge i (T+m+h)
  obtain ⟨c,lateC,onC⟩ := later_high edge i (b+m+(a-i).toNat)
  obtain ⟨t,lateT,_,fail⟩ := conflict edge hp rep c (by omega) (by omega)
  obtain ⟨_,bad⟩ := leak rep (by omega) fail
  obtain ⟨u,loU,hiU,onU,after⟩ := last_true onC lateT
  obtain ⟨v,loV,hiV,shortV,onV,clearV⟩ := starter gap pos onU (by omega)
  obtain ⟨w,loW,hiW,onW,afterW⟩ := last_true onB (show b ≤ v-1 by omega)
  obtain ⟨z,loZ,hiZ,shortZ,onZ,clearZ⟩ := starter gap pos onW (by omega)
  have apart : w < v-h := by
    by_cases d : v-h ≤ w
    · rw [clearV w d (by omega)] at onW
      contradiction
    omega
  have big : m ≤ h := by unfold separation pad at long;omega
  have room := gap z v (by omega) onZ onV (by omega)
  have wall (y : Row) (eq : ∀ j, T ≤ j → run y j i = run x j i) :
      Wall (run y v) i m := by
    apply ready_after pos long (s:=z) (by omega) room
    · intro j lo hi
      rw [eq _ (by omega),clearZ _ lo hi]
    · rw [eq _ (by omega),onZ]
    · intro j lo hi
      rw [eq _ (by omega),afterW _ (by omega) (by omega)]
  have A := wall x (by intros;rfl)
  have B := wall (run x p) (by
    intro j hj
    rw [← run_add,Nat.add_comm p,rep j hj])
  have eq := Burst.compare (h:=t+1-v-m) (u:=t-v) A B (by
    intro j
    rw [← run_add,← run_add,← run_add,Nat.add_comm p,rep _ (by omega)])
    (by intro j lo hi
        rw [← run_add]
        exact after _ (by omega) (by omega))
    (by omega)
  rw [← run_add,← run_add,← run_add,Nat.add_sub_of_le (by omega : v ≤ t),Nat.add_comm p] at eq
  exact bad eq.symm

/-- Every distance scale contains a separation between two high
samples. These are arbitrary samples, so intervening bits may vary. -/
theorem high_distance (edge : Edge x a) (hp : 0 < p) (rep : Repeats x i T p)
    (m : Nat) (pos : 0 < m) :
    ∃ u d, T ≤ u ∧ m ≤ d ∧ d < m + separation m ∧
      run x u i = true ∧ run x (u+d) i = true := by
  apply Classical.byContradiction
  intro none
  apply no_spaced edge hp rep pos (Nat.le_refl (separation m))
  intro u v lo left right start
  by_cases ok : u+m+separation m ≤ v
  · exact ok
  exact False.elim (none ⟨u,v-u,lo,by omega,by omega,left,by rwa [Nat.add_sub_of_le (by omega : u ≤ v)]⟩)

/-- Right endpoints of disjoint intervals of high-sample distances. -/
def highSpan : Nat → Nat
  | 0 => 1
  | k+1 => highSpan k + separation (highSpan k)

private theorem span_pos (k : Nat) : 0 < highSpan k := by
  induction k with
  | zero => decide
  | succ k ih => rw [highSpan]; omega

/-- Count ordered pairs of high samples. The first time lies in
[T,T+p), and the distance to the second lies in [s,s+n). -/
private def pairs (x : Row) (i : Int) (T s n : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => pairs x i T s n p +
      if run x (T+p) i then weight x i true (T+p+s) n else 0

private theorem pairs_add (x : Row) (i : Int) (T s m n p : Nat) :
    pairs x i T s (m+n) p = pairs x i T s m p + pairs x i T (s+m) n p := by
  induction p with
  | zero => simp [pairs]
  | succ p ih =>
    rw [pairs,pairs,pairs,ih,
      weight_add x i true (T+p+s) m n,Nat.add_assoc (T+p) s m]
    cases run x (T+p) i <;> simp <;> omega

private theorem pairs_total (rep : Repeats x i T p) (r : Nat) :
    pairs x i T 0 p r = weight x i true T p * weight x i true T r := by
  induction r with
  | zero => simp [pairs,weight]
  | succ r ih =>
    rw [pairs,ih,weight_period rep true (show T ≤ T+r+0 by omega)]
    conv => rhs; arg 2; rw [weight]
    cases run x (T+r) i <;> simp [Nat.mul_add]

private theorem pairs_self (x : Row) (i : Int) (T p : Nat) :
    pairs x i T 0 1 p = weight x i true T p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pairs,ih,weight]
    conv => rhs; rw [weight]
    cases e : run x (T+p) i <;> simp [weight,e]

private theorem pairs_hit {r d : Nat} (lo : T ≤ r) (hi : r < T+p)
    (left : s ≤ d) (right : d < s+n)
    (on : run x r i = true) (other : run x (r+d) i = true) :
    0 < pairs x i T s n p := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [pairs]
    by_cases last : r = T+p
    · subst r
      have h := weight_of_hit (s:=T+p+s) (n:=n) (by omega) (by omega) other
      rw [if_pos on]
      omega
    have := ih (by omega)
    omega

private theorem reduce_time (hp : 0 < p) (rep : Repeats x i T p)
    {u d : Nat} (late : T ≤ u) (on : run x u i = true) (other : run x (u+d) i = true) :
    ∃ r, T ≤ r ∧ r < T+p ∧ run x r i = true ∧ run x (r+d) i = true := by
  let k := (u-T)/p
  let r := T+(u-T)%p
  have hi := Nat.mod_lt (u-T) hp
  have time : r+p*k = u := by
    have := Nat.mod_add_div (u-T) p
    unfold k r;omega
  have lo : T ≤ r := by unfold r; omega
  refine ⟨r,lo,by unfold r;omega,?_,?_⟩
  · rwa [← rep.mult r lo k,time]
  · rwa [← rep.mult (r+d) (by omega) k,show r+d+p*k=u+d by omega]

private theorem pairs_inside (edge : Edge x a) (hp : 0 < p) (rep : Repeats x i T p)
    (k : Nat) (large : highSpan k ≤ n) :
    weight x i true T p + k ≤ pairs x i T 0 n p := by
  induction k generalizing n with
  | zero =>
    rw [highSpan] at large
    have split := pairs_add x i T 0 1 (n-1) p
    rw [Nat.add_sub_of_le large,pairs_self] at split
    omega
  | succ k ih =>
    rw [highSpan] at large
    obtain ⟨u,d,late,lo,hi,on,other⟩ := high_distance edge hp rep _ (span_pos k)
    obtain ⟨r,rt,rp,yes,again⟩ := reduce_time hp rep late on other
    have count := pairs_hit (n:=n-highSpan k) rt rp lo (by omega) yes again
    have earlier := ih (n:=highSpan k) (Nat.le_refl _)
    have split := pairs_add x i T 0 (highSpan k) (n-highSpan k) p
    rw [Nat.add_sub_of_le (by omega : highSpan k ≤ n),Nat.zero_add] at split
    omega

private theorem pairs_outside (edge : Edge x a) (hp : 0 < p) (rep : Repeats x i T p)
    (k : Nat) (large : highSpan k ≤ n) (fit : n ≤ p) :
    k ≤ pairs x i T (p+1-n) (n-1) p := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [highSpan] at large
    have pos := span_pos k
    obtain ⟨u,d,late,lo,hi,on,other⟩ := high_distance edge hp rep _ pos
    have back : run x (u+d+(p-d)) i = true := by
      rw [show u+d+(p-d)=u+p by omega,rep u late,on]
    obtain ⟨r,rt,rp,yes,again⟩ := reduce_time hp rep (by omega) other back
    have count := pairs_hit (s:=p+1-n) (n:=n-highSpan k) rt rp (by omega) (by omega) yes again
    have earlier := ih (n:=highSpan k) (Nat.le_refl _) (by omega)
    have split := pairs_add x i T (p+1-n) (n-highSpan k) (highSpan k-1) p
    rw [show n-highSpan k+(highSpan k-1)=n-1 by omega,
      show p+1-n+(n-highSpan k)=p+1-highSpan k by omega] at split
    omega

/-- Disjoint intervals of positive and negative circular distances.
Each interval requires its own ordered pair of distinct ones. -/
theorem high_weight (edge : Edge x a) (hp : 0 < p) (rep : Repeats x i T p)
    (k : Nat) (long : 2 * highSpan k ≤ p+1) :
    weight x i true T p + 2*k ≤ weight x i true T p * weight x i true T p := by
  have pos := span_pos k
  have f := pairs_inside edge hp rep k (n:=p+1-highSpan k) (by omega)
  have b := pairs_outside edge hp rep k (n:=highSpan k) (Nat.le_refl _) (by omega)
  have sum := pairs_add x i T 0 (p+1-highSpan k) (highSpan k-1) p
  rw [show p+1-highSpan k+(highSpan k-1)=p by omega,Nat.zero_add,pairs_total rep] at sum
  omega

/-- For each fixed bound on the number of ones per period, the
period length is bounded too. The bound grows very quickly. -/
theorem high_weight_bound (edge : Edge x a) (hp : 0 < p) (rep : Repeats x i T p)
    (bound : weight x i true T p ≤ n) :
    p+1 < 2 * highSpan ((n*(n-1))/2+1) := by
  by_cases lt : p+1 < 2 * highSpan ((n*(n-1))/2+1)
  · exact lt
  have need := high_weight edge hp rep _ (Nat.le_of_not_gt lt)
  have avail := Nat.mul_le_mul bound (Nat.sub_le_sub_right bound 1)
  rw [Nat.mul_sub,Nat.mul_one] at avail
  omega

theorem center_high_distance (hp : 0 < p) (rep : Repeats Counter.one 0 T p)
    (m : Nat) (pos : 0 < m) :
    ∃ u d, T ≤ u ∧ m ≤ d ∧ d < m + separation m ∧
      run Counter.one u 0 = true ∧ run Counter.one (u+d) 0 = true :=
  high_distance single hp rep m pos

theorem center_high_weight (hp : 0 < p) (rep : Repeats Counter.one 0 T p)
    (k : Nat) (long : 2 * highSpan k ≤ p+1) :
    weight Counter.one 0 true T p + 2*k ≤
      weight Counter.one 0 true T p * weight Counter.one 0 true T p :=
  high_weight single hp rep k long

theorem center_high_weight_bound (hp : 0 < p) (rep : Repeats Counter.one 0 T p)
    (bound : weight Counter.one 0 true T p ≤ n) :
    p+1 < 2 * highSpan ((n*(n-1))/2+1) :=
  high_weight_bound single hp rep bound

end Rule30.Center
