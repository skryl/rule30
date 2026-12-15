import Rule30.CenterBurst

/-!
Quantitative bounds on how often a periodic center column must change.
A failure of the neighboring column to repeat determines a sample time
with earlier zeros at every geometric scale.
-/

namespace Rule30.Center

/-- Number of occurrences of the given bit in the time interval [s,s+n). -/
def weight (x : Row) (i : Int) (v : Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => weight x i v s n + (decide (run x (s+n) i = v)).toNat

variable {x : Row} {a i : Int} {s m n p t T : Nat} {v : Bool}

theorem weight_add (x : Row) (i : Int) (v : Bool) (s m n : Nat) :
    weight x i v s (m+n) = weight x i v s m + weight x i v (s+m) n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [← Nat.add_assoc,weight,ih,weight,← Nat.add_assoc,← Nat.add_assoc]

theorem weight_of_hit (lo : s ≤ t) (hi : t < s+n) (hit : run x t i = v) :
    0 < weight x i v s n := by
  have a := weight_add x i v s (t-s+1) (n-(t-s+1))
  rw [Nat.add_sub_of_le (by omega : t-s+1 ≤ n),weight,Nat.add_sub_of_le lo,
    decide_eq_true hit,Bool.toNat_true] at a
  omega

theorem weight_period (rep : Repeats x i T p) (v : Bool) (late : T ≤ s) :
    weight x i v s p = weight x i v T p := by
  induction s with
  | zero => rw [show T=0 by omega]
  | succ s ih =>
    by_cases eq : T=s+1
    · rw [eq]
    have r := weight_add x i v s 1 p
    rw [Nat.add_comm 1 p,weight,rep s (by omega),
      ih (by omega),weight,weight] at r
    simp only [Nat.add_zero,Nat.zero_add] at r
    omega

/-- At any late failure of the neighbor's period, there is a low sample
between 4n and 11n+1−⌊n/5⌋ ticks earlier, for every n in range. -/
theorem low_distance_fast (rep : Repeats x i T p) (pos : 0 < n)
    (late : T+(11*n+1-n/5) ≤ t)
    (fail : run x (t+p) (i-1) ≠ run x t (i-1)) :
    ∃ d, 4*n ≤ d ∧ d ≤ (11*n+1-n/5) ∧ run x (t-d) i = false := by
  apply Classical.byContradiction
  intro none
  let r := t-((11*n+1-n/5))
  have high (k : Nat) (hk : k < (7*n+2-n/5)) : run (run x r) k i = true := by
    rw [← run_add]
    cases h : run x (r+k) i with
    | true => rfl
    | false =>
      apply False.elim
      apply none
      refine ⟨t-(r+k),by unfold r; omega,by unfold r; omega,?_⟩
      rwa [show t-(t-(r+k))=r+k by unfold r; omega]
  obtain ⟨_,ne⟩ := leak rep (by omega) fail
  have eq := shield_fast (x:=run x r) (y:=run x (r+p)) high (by
    intro u
    rw [← run_add,← run_add,show r+p+u = r+u+p by omega,rep _ (by unfold r; omega)])
    (n:=n) (by omega) (4*n-1) 1 (by omega) (by omega)
  rw [← run_add,← run_add,show r+((7*n+2-n/5)+(4*n-1))=t by unfold r; omega,
    show r+p+((7*n+2-n/5)+(4*n-1))=t+p by unfold r;omega,Int.natCast_one] at eq
  exact ne eq.symm

/-- At any late failure of the neighbor's period, there is a low sample
between 4n and 11n+1 ticks earlier, for every n in range. -/
theorem low_distance (rep : Repeats x i T p) (pos : 0 < n)
    (late : T+11*n+1 ≤ t)
    (fail : run x (t+p) (i-1) ≠ run x t (i-1)) :
    ∃ d, 4*n ≤ d ∧ d ≤ 11*n+1 ∧ run x (t-d) i = false := by
  obtain ⟨d,lo,hi,bit⟩ := low_distance_fast rep pos (by omega) fail
  exact ⟨d,lo,by omega,bit⟩

private theorem many_low (rep : Repeats x i T p)
    (fail : run x (t+p) (i-1) ≠ run x t (i-1))
    (k : Nat) (late : T+n ≤ t+1) (room : 8*3^k ≤ n) :
    k+1 ≤ weight x i false (t+1-n) n := by
  induction k generalizing n with
  | zero =>
    apply weight_of_hit (t:=t) (by omega) (by omega)
    exact (leak rep (by omega) fail).1
  | succ k ih =>
    rw [Nat.pow_succ] at room
    let m := 8*3^k
    have pos : 0 < 3^k := Nat.pow_pos (by decide)
    obtain ⟨d,lo,hi,zero⟩ := low_distance (n:=2*3^k) rep (by omega) (by omega) fail
    have now := weight_of_hit (s:=t+1-n) (n:=n-m) (by omega) (by unfold m;omega) zero
    have more := ih (n:=m) (by unfold m; omega) (Nat.le_refl _)
    have split := weight_add x i false (t+1-n) (n-m) m
    rw [show n-m+m=n by unfold m;omega,show t+1-n+(n-m)=t+1-m by unfold m;omega] at split
    omega

/-- The number of zeros in a periodic block grows at least
logarithmically with the length, including for arbitrary preperiods. -/
theorem low_weight (edge : Edge x a) (rep : Repeats x i T p)
    (k : Nat) (length : 8*3^k ≤ p) : k+1 ≤ weight x i false T p := by
  have pp : 0 < 3^k := Nat.pow_pos (by decide)
  obtain ⟨t,late,_,fail⟩ := conflict edge (by omega) rep (T+p+(a-i).toNat) (by omega) (by omega)
  have w := many_low rep fail k (n:=p) (by omega) length
  rwa [weight_period rep false (by omega)] at w

theorem center_low_weight (rep : Repeats Counter.one 0 T p)
    (k : Nat) (length : 8*3^k ≤ p) : k+1 ≤ weight Counter.one 0 false T p :=
  low_weight single rep k length

end Rule30.Center
