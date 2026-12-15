import Rule30.CenterWeight

/-!
Unconditional occurrence bounds for Wolfram Prize Problem 2.

A fixed high cell forces a spatial checkerboard. The equal pairs in the
leading marker propagate into the checkerboard's interval, using the
same lemmas that give deadlines for the stationary alarm detectors.
During a low run the right neighbor is monotone. The leading edge also
limits how long that neighbor can stay low.

A finite inverse check limits the time to the next high unless
there were three nearby highs. Counting those highs together improves
the growth factor for their cumulative count from 16/5 to 8/5.

No periodicity hypothesis is used. Logarithmic occurrence counts alone
do not imply that the limiting frequency of either bit is one half.
-/

namespace Rule30.Center.Windows

variable {x : Row} {a b i z : Int} {s t d k : Nat}

/-- An equal pair from an older row moves right by one to four sites
per tick. It cannot enter a strip forced to alternate by a high run. -/
theorem pair_limit (equal : run x (s-k) a = run x (s-k) (a+1))
    (high : ∀ j ≤ d, run x (s+j) i = true)
    (old : k ≤ s) (left : i-↑d-↑k ≤ a) (right : a+1 ≤ i-4*↑k) : False := by
  obtain ⟨j,lo,hi,eq⟩ := Plan.ShortAlarm.advance (x:=run x (s-k)) (j:=a) equal k
  rw [← run_add,Nat.sub_add_cancel old] at eq
  exact Plan.ShortAlarm.stripe (x:=run x s) (i:=i) d
    (fun t ht => by rw [← run_add,high t ht]) j (by omega) (by omega) eq

/-- In either leading marker 11001000 or 11011110 the fifth site is
high and the following two sites are equal. -/
private theorem marker_bits (edge : Edge x z) (old : 8 ≤ t) :
    run x t (z-t+4) = true ∧ run x t (z-t+5) = run x t (z-t+5+1) := by
  have h := marker (x:=run x (t-8)) (b:=z-t+8) (i:=z-t-2) (by
    intro u hu
    rw [← run_add,show z-↑t+8-↑u=z-↑(t-8+u) by omega]
    exact ⟨by omega,(edge.after _).1,fun j _ hj => (edge.after _).2 _ hj⟩)
  rw [← run_add,Nat.sub_add_cancel old,show z-↑t+8-8=z-↑t by omega] at h
  rw [show z-↑t+5+1=z-↑t+6 by omega]
  have get (j : Nat) (hj : j < 8) := word_bit (run x t) (z-t) hj
  have g4 := get 4 (by decide)
  have g5 := get 5 (by decide)
  have g6 := get 6 (by decide)
  norm_cast at g4 g5 g6
  rw [← g4,← g5,← g6]
  rcases h with eq|eq <;> rw [eq] <;> decide

/-- A high run starting at the original left edge has a low sample
by this deadline, independently of all initial bits to its right. -/
theorem zero_by (edge : Edge x i) (old : 8 ≤ s) :
    ∃ t, s ≤ t ∧ t ≤ 2*s-2*((s-6)/5)-5 ∧ run x t i = false := by
  apply Classical.byContradiction
  intro miss
  have high (u : Nat) (lo : s ≤ u) (hi : u ≤ 2*s-2*((s-6)/5)-5) :
      run x u i = true := by
    cases e : run x u i with
    | true => rfl
    | false => exact False.elim (miss ⟨u,lo,hi,e⟩)
  let k := (s-6)/5
  have eq := (marker_bits edge (t:=s-k) (by unfold k;omega)).2
  apply pair_limit (s:=s) (k:=k) (d:=s-2*k-5) (i:=i) eq _ (by unfold k;omega)
    (by unfold k;omega) (by unfold k;omega)
  intro j hj
  exact high _ (by omega) (by unfold k at *;omega)

/-- A prolonged initial silence on both sites would recover a zero
at the fifth site of the marker. -/
private theorem rises (edge : Edge x i) (old : 8 ≤ s)
    (low : ∀ j, s ≤ j → j ≤ 2*s-4 → run x j i = false) :
    run x (2*s-5) (i+1) = true := by
  cases h : run x (2*s-5) (i+1) with
  | true => rfl
  | false =>
    have quiet (j : Nat) (l : s ≤ j) (r : j ≤ 2*s-5) : run x j (i+1) = false := by
      cases e : run x j (i+1) with
      | false => rfl
      | true =>
        have bad := stays e r (fun u a b => low u (by omega) (by omega))
        exact bad.symm.trans h
    have pair (u : Nat) (hu : u ≤ s-5) : run (run x s) u (i-1) = false ∧
        run (run x s) u (i-1+1) = false := by
      rw [← run_add,Int.sub_add_cancel]
      have eq := low (s+u+1) (by omega) (by omega)
      rw [run,step,localRule,low (s+u) (by omega) (by omega),
          quiet (s+u) (by omega) (by omega)] at eq
      exact ⟨by simpa using eq,low _ (by omega) (by omega)⟩
    have off := Plan.ShortAlarm.blank (s-5) pair (i-↑s+4) (by omega) (by omega)
    rw [(marker_bits edge old).1] at off
    contradiction

/-- Once the right neighbor is high, a low center run is bounded by
the same checkerboard argument with its right boundary shifted one site. -/
theorem after_rise (edge : Edge x i) (on : run x s (i+1) = true) (old : 10 ≤ s) :
    ∃ t, s ≤ t ∧ t ≤ 2*s-2*((s-5)/5)-5 ∧ run x t i = true := by
  apply Classical.byContradiction
  intro miss
  have low (j : Nat) (lo : s ≤ j) (hi : j ≤ 2*s-2*((s-5)/5)-5) :
      run x j i = false := by
    cases e : run x j i with
    | false => rfl
    | true => exact False.elim (miss ⟨j,lo,hi,e⟩)
  let k := (s-5)/5
  have eq := (marker_bits edge (t:=s-k) (by unfold k;omega)).2
  apply pair_limit (s:=s) (k:=k) (d:=s-2*k-4) (i:=i+1) eq _ (by unfold k;omega)
    (by unfold k;omega) (by unfold k;omega)
  intro j hj
  exact stays on (by omega) (fun v l r => low v l (by unfold k at *;omega))

/-- First force a high right neighbor, then use the complementary
pair to limit the remainder of a low run. -/
theorem one_by (edge : Edge x i) (old : 8 ≤ s) :
    ∃ t, s ≤ t ∧ t ≤ 2*(2*s-5)-2*((2*s-10)/5)-5 ∧ run x t i = true := by
  apply Classical.byContradiction
  intro miss
  have low (j : Nat) (lo : s ≤ j) (hi : j ≤ 2*(2*s-5)-2*((2*s-10)/5)-5) :
      run x j i = false := by
    cases e : run x j i with
    | false => rfl
    | true => exact False.elim (miss ⟨j,lo,hi,e⟩)
  have on := rises edge old (fun j a b => low j a (by omega))
  obtain ⟨j,left,right,hit⟩ := after_rise edge on (by omega)
  have adjust : (2*s-5-5)/5=(2*s-10)/5 := by omega
  rw [adjust] at right
  rw [low j (by omega) right] at hit
  contradiction

/-- The simple window bounds hold for every left-bounded nonempty seed
at its original leftmost site. -/
theorem window (edge : Edge x i) (v : Bool) (old : 8 ≤ s) :
    ∃ t, s ≤ t ∧ t < (if v then 16 else 8)*s/5 ∧ run x t i = v := by
  cases v with
  | false =>
    obtain ⟨t,l,r,h⟩ := zero_by edge old
    exact ⟨t,l,by change t < 8*s/5;omega,h⟩
  | true =>
    obtain ⟨t,l,r,h⟩ := one_by edge old
    exact ⟨t,l,by change t < 16*s/5;omega,h⟩

variable {m n : Nat}

/-- Count disjoint windows without using real numbers or logarithms. -/
theorem count (edge : Edge x i) (v : Bool) (old : 8 ≤ s)
    (room : s*(if v then 16 else 8)^k ≤ n*5^k) :
    weight x i v 0 s + k ≤ weight x i v 0 n := by
  let r := if v then 16 else 8
  change s*r^k ≤ n*5^k at room
  induction k generalizing s with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at room
    have sum := weight_add x i v 0 s (n-s)
    rw [Nat.add_sub_of_le room] at sum
    omega
  | succ k ih =>
    let m := r*s/5
    obtain ⟨t,left,right,atT⟩ := window edge v old
    change t < m at right
    have fit : m*r^k ≤ n*5^k := by
      have h : 5*(m*r^k) ≤ 5*(n*5^k) := calc
        _ = (5*m)*r^k := by rw [Nat.mul_assoc]
        _ ≤ (r*s)*r^k := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
        _ = s*r^(k+1) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ n*5^(k+1) := room
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
      omega
    have rest := ih (s:=m) (by omega) fit
    have now := weight_of_hit (s:=s) (n:=m-s) left (by omega) atT
    have sum := weight_add x i v 0 s (m-s)
    rw [Nat.add_sub_of_le (by omega : s ≤ m),Nat.zero_add] at sum
    omega

open Reverse

variable {p q : Nat}

-- The rightmost two input bits remain free at every inverse step.
-- Starting with twelve blank sites after a high, a history consisting
-- of nineteen lows or a single additional high is impossible.
set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem checks :
    many 12 (stepBack 12 [0] true) false 19 = [] ∧
    ∀ d : Fin 19, many 12
      (stepBack 12 (many 12 (stepBack 12 [0] true) false d.val) true)
      false (18-d.val) = [] := by decide +kernel

/-- If a high is followed by twelve blank samples on both sites, there
must be two more highs in the preceding nineteen ticks. -/
theorem crowded (old : 19 ≤ p) (hit : run x p i = true)
    (quiet : ∀ j ≤ 11, run x (p+1+j) i = false ∧ run x (p+1+j) (i+1) = false) :
    ∃ a b, p-19 ≤ a ∧ a < b ∧ b < p ∧ run x a i = true ∧ run x b i = true := by
  have off : word (run x (p+1)) (i+1) 12 = 0 := by
    apply word_zero
    intro j hj
    exact Plan.ShortAlarm.blank (x:=run x (p+1)) (i:=i) 11
      (fun k hk => by rw [← run_add];exact quiet k hk) _ (by omega) (by omega)
  have back := stepBack_ok (x:=run x p) (v:=[0]) (i:=i) (n:=12)
    (show word (run x (p+1)) (i+1) 12 ∈ [0] by simp [off])
  rw [hit] at back
  apply Classical.byContradiction
  intro miss
  by_cases another : ∃ b, p-19 ≤ b ∧ b < p ∧ run x b i = true
  · obtain ⟨b,lo,hi,on⟩ := another
    have others (a : Nat) (l : p-19 ≤ a) (r : a < p) (ne : a ≠ b) :
        run x a i = false := by
      cases h : run x a i with
      | false => rfl
      | true =>
        apply False.elim
        apply miss
        by_cases ab : a < b
        · exact ⟨a,b,l,ab,hi,h,on⟩
        exact ⟨b,a,lo,by omega,r,on,h⟩
    let d := p-(b+1)
    have middle := many_ok (x:=run x (b+1)) (i:=i) (n:=12) (t:=d) (c:=false)
      (v:=stepBack 12 [0] true)
      (by
        intro j hj
        rw [← run_add]
        exact others (b+1+j) (by omega) (by unfold d at hj;omega) (by omega))
      (by rw [← run_add,show b+1+d=p by unfold d;omega];exact back)
    have prior := stepBack_ok (x:=run x b) (i:=i) middle
    rw [on] at prior
    have bad := many_ok (x:=run x (p-19)) (i:=i) (n:=12) (t:=18-d) (c:=false)
      (v:=stepBack 12 (many 12 (stepBack 12 [0] true) false d) true)
      (by
        intro j hj
        rw [← run_add]
        exact others (p-19+j) (by omega) (by unfold d at hj;omega)
          (by unfold d at hj;omega))
      (by rw [← run_add,show p-19+(18-d)=b by unfold d;omega];exact prior)
    rw [checks.2 ⟨d,by unfold d;omega⟩] at bad
    exact List.not_mem_nil bad
  · have bad := many_ok (x:=run x (p-19)) (i:=i) (n:=12) (t:=19) (c:=false)
      (v:=stepBack 12 [0] true) (by
        intro j hj
        rw [← run_add]
        cases h : run x (p-19+j) i with
        | false => rfl
        | true => exact False.elim (another ⟨_,by omega,by omega,h⟩))
      (by rw [← run_add,Nat.sub_add_cancel old];exact back)
    rw [checks.1] at bad
    exact List.not_mem_nil bad

private theorem last_high (hit : run x p i = true) (before : p < n) :
    ∃ q, p ≤ q ∧ q < n ∧ run x q i = true ∧
      ∀ j, q < j → j < n → run x j i = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases h : run x n i with
    | true => exact ⟨n,by omega,by omega,h,by intros;omega⟩
    | false =>
      have ne : p ≠ n := by intro eq;rw [eq,h] at hit;contradiction
      obtain ⟨q,l,r,on,low⟩ := ih (by omega)
      refine ⟨q,l,by omega,on,?_⟩
      intro j a b
      by_cases e : j=n
      · rwa [e]
      exact low _ a (by omega)

private theorem added {v : Bool} (hit : run x p i = v) (before : p < n) :
    weight x i v 0 p + 1 ≤ weight x i v 0 n := by
  have h := weight_of_hit (s:=p) (n:=n-p) (by omega) (by omega) hit
  have split := weight_add x i v 0 p (n-p)
  rw [Nat.add_sub_of_le (by omega : p ≤ n),Nat.zero_add] at split
  omega

/-- Charge either one high to a short interval or three highs to a
longer one. Shifting time by 32 absorbs the twelve recovery ticks. -/
theorem charge (edge : Edge x i) (old : 8 ≤ s)
    (room : (s+32)*8^3 ≤ (n+32)*5^3) :
    ∃ m d : Nat, s ≤ m ∧ (d=1 ∨ d=3) ∧
      (n+32)*5^d ≤ (m+32)*8^d ∧ weight x i true 0 m + d ≤ weight x i true 0 n := by
  change (s+32)*512 ≤ (n+32)*125 at room
  obtain ⟨p,pl,pr,hit⟩ := one_by edge (s:=s+19) (by omega)
  obtain ⟨q,ql,qr,on,low⟩ := last_high hit (n:=n) (by omega)
  have last := added on qr
  by_cases near : (n+32)*5 ≤ (q+32)*8
  · exact ⟨q,1,by omega,Or.inl rfl,near,last⟩
  have quiet (j : Nat) (hj : j ≤ 11) :
      run x (q+1+j) i = false ∧ run x (q+1+j) (i+1) = false := by
    refine ⟨low _ (by omega) (by omega),?_⟩
    cases h : run x (q+1+j) (i+1) with
    | false => rfl
    | true =>
      obtain ⟨t,l,r,on⟩ := after_rise edge h (by omega)
      rw [low _ (by omega) (by omega)] at on
      exact False.elim (Bool.false_ne_true on)
  obtain ⟨a,b,lo,ab,bq,f,g⟩ := crowded (by omega) on quiet
  have bound : n*5 ≤ 16*q := by
    obtain ⟨t,l,r,h⟩ := one_by edge (s:=q+1) (by omega)
    by_cases small : t < n
    · rw [low t (by omega) small] at h
      exact False.elim (Bool.false_ne_true h)
    omega
  refine ⟨a,3,by omega,Or.inr rfl,?_,?_⟩
  · change (n+32)*125 ≤ (a+32)*512
    omega
  · have first := added f ab
    have second := added g bq
    omega

variable {A B C : Nat}

private theorem scale_back (room : A*8^k ≤ B*5^k) (le : d ≤ k)
    (step : B*5^d ≤ C*8^d) : A*8^(k-d) ≤ C*5^(k-d) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 8) (n:=d))
  calc
    _ = A*8^k := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le]
    _ ≤ B*5^k := room
    _ = (B*5^d)*5^(k-d) := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le le]
    _ ≤ (C*8^d)*5^(k-d) := Nat.mul_le_mul_right _ step
    _ = _ := by ac_rfl

private theorem scale_weaken (room : A*8^k ≤ B*5^k) (le : d ≤ k) :
    A*8^d ≤ B*5^d := by
  have h := scale_back room (show k-d ≤ k by omega)
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by decide : 5 ≤ 8) _))
  rwa [show k-(k-d)=d by omega] at h

private theorem monotone {v : Bool} (ord : s ≤ n) :
    weight x i v 0 s ≤ weight x i v 0 n := by
  have split := weight_add x i v 0 s (n-s)
  rw [Nat.add_sub_of_le ord] at split
  omega

/-- Every three available scales allow the proof to consume either
one scale or three. At most two unused scales remain at the end. -/
theorem count_high (edge : Edge x i) (old : 8 ≤ s)
    (room : (s+32)*8^k ≤ (n+32)*5^k) :
    weight x i true 0 s + k ≤ weight x i true 0 n + 2 := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    by_cases small : k < 3
    · have h := scale_weaken room (Nat.zero_le _)
      simp only [Nat.pow_zero,Nat.mul_one] at h
      have m := monotone (x:=x) (i:=i) (v:=true) (show s ≤ n by omega)
      omega
    obtain ⟨m,d,_,sizes,fit,add⟩ := charge edge old
      (scale_weaken room (by omega : 3 ≤ k))
    have prior := ih (k-d) (by omega) (n:=m) (scale_back room (by omega) fit)
    omega

/-- For the short initial segment use the verified bit-parallel orbit. -/
private def ones : Nat → Nat
  | 0 => 0
  | n+1 => ones n + (Counter.read n n).toNat

private theorem ones_eq (n : Nat) : weight Counter.one 0 true 0 n = ones n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight,ones,ih,Counter.read_eq]
    simp [Carrier.ray]

theorem prefix_high (room : 8*8^k ≤ n*5^k) :
    5+k ≤ weight Counter.one 0 true 0 n := by
  have base : ones 8=5 ∧ ones 13=7 ∧ ones 20=11 := by decide +kernel
  by_cases early : k < 4
  · have h8 := monotone (x:=Counter.one) (i:=0) (v:=true) (n:=n) (s:=8)
    have h13 := monotone (x:=Counter.one) (i:=0) (v:=true) (n:=n) (s:=13)
    have h20 := monotone (x:=Counter.one) (i:=0) (v:=true) (n:=n) (s:=20)
    rw [ones_eq 8,base.1] at h8
    rw [ones_eq 13,base.2.1] at h13
    rw [ones_eq 20,base.2.2] at h20
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp at room <;> omega
  have fit : (20+32)*8^(k-4) ≤ (n+32)*5^(k-4) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 5^4)
    calc
      _ = ((20+32)*5^4)*8^(k-4) := by ac_rfl
      _ ≤ (8*8^4)*8^(k-4) := Nat.mul_le_mul_right _ (by decide)
      _ = 8*8^k := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega : 4 ≤ k)]
      _ ≤ n*5^k := room
      _ ≤ (n+32)*5^k := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [Nat.mul_assoc (n+32) (5^(k-4)),← Nat.pow_add,
                    Nat.sub_add_cancel (by omega : 4 ≤ k)]
  have result := count_high single (by decide : 8 ≤ 20) fit
  rw [ones_eq 20,base.2.2] at result
  omega

end Rule30.Center.Windows

namespace Rule30.Center

/-- Both colors occur in every indicated window, without assuming
eventual periodicity. The end of the window is excluded. -/
theorem center_window (v : Bool) {s : Nat} (old : 8 ≤ s) :
    ∃ t, s ≤ t ∧ t < (if v then 16 else 8)*s/5 ∧ run Counter.one t 0 = v :=
  Windows.window single v old

/-- For each k, at least k+3 zeros and k+5 ones occur among the
first N center samples when N ≥ 8·(8/5)^k. The initial bit is sample 0. -/
theorem center_prefix_count (v : Bool) {N k : Nat} (room : 8*8^k ≤ N*5^k) :
    (if v then 5 else 3) + k ≤ weight Counter.one 0 v 0 N := by
  cases v with
  | true => exact Windows.prefix_high room
  | false =>
    have h := Windows.count single false (by decide : 8 ≤ 8) (k:=k) (n:=N) room
    have base : weight Counter.one 0 false 0 8 = 3 := by decide +kernel
    rwa [base] at h

end Rule30.Center
