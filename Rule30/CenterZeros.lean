import Rule30.CenterCycle
import Rule30.CenterWeight

/-!
At every late discrepancy of a neighbor there must be at least two
other low samples during the preceding 23 ticks. The mismatch itself
requires a third low. The certificate only needs seven right cells.
-/

namespace Rule30.Center.Zeros
open Masks Cycle Reverse

private def past (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => pre 7 true (past a n)

private def signal (g : Nat) := decide (g ≤ 6 ∧ g % 2 = 0)

private theorem table : ∀ g : Fin 23,
    past (pre 7 false (past (mask 7 false (signal g.val)) g.val)) (22-g.val) =
      full 7 := by decide +kernel

variable {x : Row} {i : Int} {T p s n b t : Nat}

private def At (x : Row) (i : Int) (s a : Nat) := Member (run x s) i 7 a

private theorem pass {c : Bool} {a : Nat} (v : At x i s (pre 7 c a)) (bit : run x s i = c) :
    At x i (s+1) a := by
  rw [← bit] at v
  exact pre_step _ _ _ _ v

private theorem past_ok {a : Nat}
    (v : At x i s (past a n)) (high : Holds x i s n true) :
    At x i (s+n) a := by
  induction n generalizing s with
  | zero => exact v
  | succ n ih =>
    have first : run x s i = true := high 0 (by omega)
    rw [past] at v
    rw [show s+(n+1)=s+1+n by omega]
    apply ih (pass v first)
    intro j hj
    rw [show s+1+j=s+(j+1) by omega,high _ (by omega)]

private theorem single_low (lo : s ≤ b) (hi : b < s+23) (atB : run x b i = false)
    (atEnd : run x (s+23) i = false)
    (other : ∀ j, s ≤ j → j < s+23 → j ≠ b → run x j i = true) :
    run x (s+23) (i+1) = signal (s+23-(b+1)) := by
  let g := s+23-(b+1)
  have init : At x i s
      (past (pre 7 false (past (mask 7 false (signal g)) g)) (b-s)) := by
    rw [show b-s=22-g by unfold g;omega, table ⟨g,by unfold g;omega⟩,
        At,Member,full_bit,decide_eq_true (short _ _ _)]
  have past1 := past_ok init (fun j hj => other _ (by omega) (by omega) (by omega))
  rw [Nat.add_sub_of_le lo] at past1
  have past2 := past_ok (s:=b+1) (n:=g) (a:=mask 7 false (signal g))
    (pass past1 atB) (fun j hj => other _ (by omega) (by omega) (by omega))
  rw [show b+1+g=s+23 by unfold g;omega] at past2
  exact mask_ok (by decide : 0 < 7) atEnd (by rwa [atEnd])

theorem near (rep : Repeats x i T p) (late : T+23 ≤ t)
    (fail : run x (t+p) (i-1) ≠ run x t (i-1)) :
    ∃ a b, t-23 ≤ a ∧ a < b ∧ b < t ∧
      run x a i = false ∧ run x b i = false ∧ run x t i = false := by
  obtain ⟨low,bad⟩ := leak rep (by omega) fail
  apply Classical.byContradiction
  intro none
  have same (j : Nat) (hj : T ≤ j) : run (run x p) j i = run x j i := by
    rw [← run_add,Nat.add_comm p,rep j hj]
  apply bad
  rw [Nat.add_comm t p,run_add]
  let s := t-23
  by_cases hit : ∃ b, s ≤ b ∧ b < t ∧ run x b i = false
  · obtain ⟨b,lo,hi,off⟩ := hit
    have predict (y : Row) (eq : ∀ j, T ≤ j → run y j i = run x j i) :
        run y t (i+1) = signal (t-(b+1)) := by
      have time : s+23=t := by unfold s;omega
      have out := single_low lo (by omega) ((eq b (by omega)).trans off)
        ((eq (s+23) (by omega)).trans (by rwa [time]))
      rw [time] at out
      apply out
      intro j left right ne
      rw [eq j (by omega)]
      cases h : run x j i with
      | true => rfl
      | false =>
        apply False.elim
        apply none
        by_cases ord : j < b
        · exact ⟨j,b,left,ord,hi,h,off,low⟩
        exact ⟨b,j,lo,by omega,right,off,h,low⟩
    rw [predict _ same,predict x (by intros;rfl)]
  · have pin (y : Row) (eq : ∀ j, T ≤ j → run y j i = run x j i) :
        run y t (i+1) = false := by
      have h := reset (x:=y) (i:=i) (t-9) (by
        intro j hj
        rw [eq _ (by omega)]
        cases bit : run x (t-9+j) i with
        | true => rfl
        | false => exact False.elim (hit ⟨_,by unfold s;omega,by omega,bit⟩))
      rw [show t-9+9=t by omega] at h
      exact h.1
    rw [pin _ same,pin x (by intros;rfl)]

theorem triples {z : Int} (edge : Edge x z) (hp : 0 < p)
    (rep : Repeats x i T p) (N : Nat) :
    ∃ a b c, N ≤ a ∧ a < b ∧ b < c ∧ c < a+24 ∧ run x a i = false ∧
      run x b i = false ∧ run x c i = false := by
  obtain ⟨t,late,_,fail⟩ := conflict edge hp rep (N+T+23+(z-i).toNat) (by omega) (by omega)
  obtain ⟨a,b,lo,ab,bt,atA,atB,atT⟩ := near rep (by omega) fail
  exact ⟨a,b,t,by omega,ab,bt,by omega,atA,atB,atT⟩

/-- At successive scales look for another zero strictly before the
previous window. The first thresholds are 24, 67, 186, 510. -/
def span : Nat → Nat
  | 0 => 24
  | k+1 =>
    let r := (span k + 3)/4
    11*r + 2 - r/5

theorem span_bounds (k : Nat) : 24 ≤ span k ∧ span k ≤ 24*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [span, Nat.pow_succ]
    omega

private theorem many (rep : Repeats x i T p)
    (fail : run x (t+p) (i-1) ≠ run x t (i-1))
    (k : Nat) (late : T+n ≤ t+1) (room : span k ≤ n) :
    k+3 ≤ weight x i false (t+1-n) n := by
  induction k generalizing n with
  | zero =>
    rw [span] at room
    obtain ⟨a,b,lo,ab,bt,atA,atB,atT⟩ := near rep (by omega) fail
    let s := t+1-n
    have first := weight_of_hit (s:=s) (n:=b-s) (by omega) (by omega) atA
    have middle := weight_of_hit (s:=b) (n:=t-b) (by omega) (by omega) atB
    have last := weight_of_hit (s:=t) (n:=1) (by omega) (by omega) atT
    have left := weight_add x i false s (b-s) (t-b)
    rw [Nat.add_sub_of_le (by omega : s ≤ b),show b-s+(t-b)=t-s by omega] at left
    have right := weight_add x i false s (t-s) 1
    rw [Nat.add_sub_of_le (by omega : s ≤ t),show t-s+1=n by omega] at right
    change 3 ≤ weight x i false s n
    omega
  | succ k ih =>
    let m := span k
    let r := (m+3)/4
    have pos : 24 ≤ m := (span_bounds k).1
    change 11*r+2-r/5 ≤ n at room
    have fit : m ≤ 4*r := by unfold r; omega
    obtain ⟨d,lo,hi,zero⟩ := low_distance_fast (n:=r) rep (by omega) (by omega) fail
    have now := weight_of_hit (s:=t+1-n) (n:=n-m) (by omega) (by omega) zero
    have more := ih (n:=m) (by omega) (Nat.le_refl _)
    have split := weight_add x i false (t+1-n) (n-m) m
    rw [show n-m+m=n by omega,show t+1-n+(n-m)=t+1-m by omega] at split
    omega

theorem weight_bound_fast {z : Int} (edge : Edge x z) (rep : Repeats x i T p)
    (k : Nat) (length : span k ≤ p) : k+3 ≤ weight x i false T p := by
  have pp := (span_bounds k).1
  obtain ⟨t,late,_,fail⟩ := conflict edge (by omega) rep (T+p+(z-i).toNat) (by omega) (by omega)
  have w := many rep fail k (n:=p) (by omega) length
  rwa [weight_period rep false (by omega)] at w

theorem weight_bound {z : Int} (edge : Edge x z) (rep : Repeats x i T p)
    (k : Nat) (length : 24*3^k ≤ p) : k+3 ≤ weight x i false T p :=
  weight_bound_fast edge rep k (Nat.le_trans (span_bounds k).2 length)

end Rule30.Center.Zeros

namespace Rule30.Center
variable {T p : Nat}

theorem center_three_in_24 (hp : 0 < p) (rep : Repeats Counter.one 0 T p) (N : Nat) :
    ∃ a b c, N ≤ a ∧ a < b ∧ b < c ∧ c < a+24 ∧ run Counter.one a 0 = false ∧
      run Counter.one b 0 = false ∧ run Counter.one c 0 = false :=
  Zeros.triples single hp rep N

theorem center_zeros_fast (rep : Repeats Counter.one 0 T p)
    (k : Nat) (length : Zeros.span k ≤ p) : k+3 ≤ weight Counter.one 0 false T p :=
  Zeros.weight_bound_fast single rep k length

theorem center_zeros (rep : Repeats Counter.one 0 T p)
    (k : Nat) (length : 24*3^k ≤ p) : k+3 ≤ weight Counter.one 0 false T p :=
  Zeros.weight_bound single rep k length

theorem center_three_zeros (length : 24 ≤ p) (rep : Repeats Counter.one 0 T p) :
    3 ≤ weight Counter.one 0 false T p :=
  center_zeros rep 0 length

end Rule30.Center
