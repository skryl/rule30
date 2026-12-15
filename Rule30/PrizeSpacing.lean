import Rule30.CenterHigh

/-!
Count distinct *starting phases* rather than ordered pairs of ones.
For each phase already used, remember one positive jump to a later one.
If the total cost over a period is below d, the selected phases cannot
cover every one encountered along an interval of length d starting high.
-/
namespace Rule30.Center.Spacing
open Burst

/-- One larger than the budget for the jumps selected at k scales. -/
def span : Nat → Nat
  | 0 => 1
  | k+1 => 2 * span k + separation (span k) - 1

theorem positive (k : Nat) : 0 < span k := by
  induction k with
  | zero => decide
  | succ k ih => rw [span]; omega

private def total (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f s n + f (s+n)

private def used (f : Nat → Nat) (t : Nat) := if f t = 0 then 0 else 1

variable {f g : Nat → Nat} {s n p T k u d : Nat} {x : Row} {a i : Int}

private theorem add (f : Nat → Nat) (s m n : Nat) :
    total f s (m+n) = total f s m + total f (s+m) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [← Nat.add_assoc, total, ih, total, ← Nat.add_assoc, ← Nat.add_assoc]

private theorem rotate (period : ∀ t ≥ T, f (t+p) = f t) (late : T ≤ s) :
    total f s p = total f T p := by
  induction s with
  | zero => rw [show T=0 by omega]
  | succ s ih =>
    by_cases e : T=s+1
    · rw [e]
    have h := add f s 1 p
    rw [Nat.add_comm 1 p,total,period _ (by omega),ih (by omega),total,total] at h
    simp only [Nat.add_zero,Nat.zero_add] at h
    omega

private theorem front (f : Nat → Nat) (pos : 0 < n) (s : Nat) :
    total f s n = f s + total f (s+1) (n-1) := by
  have h := add f s 1 (n-1)
  rw [show 1+(n-1)=n by omega] at h
  simpa [total] using h

private theorem replace_first (pos : 0 < p)
    (rest : ∀ j, 0 < j → j < p → g (u+j) = f (u+j)) :
    total g u p + f u = total f u p + g u := by
  have same (n : Nat) (short : n < p) : total g (u+1) n = total f (u+1) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,total,ih (by omega),Nat.add_assoc,rest _ (by omega) (by omega)]
  rw [front g pos,front f pos,same _ (by omega)]
  omega

private structure Jumps (x : Row) (i : Int) (T p : Nat) (f : Nat → Nat) : Prop where
  cyclic : ∀ t ≥ T, f (t+p) = f t
  hit : ∀ t ≥ T, 0 < f t → run x t i = true ∧ run x (t+f t) i = true

private theorem Jumps.count (h : Jumps x i T p f) (late : T ≤ s) :
    total (used f) s p = total (used f) T p :=
  rotate (fun t ht => by unfold used; rw [h.cyclic t ht]) late

/-- Following positive jumps until crossing the interval must spend
at least its length. Every jump is charged to a different start. -/
private theorem Jumps.cost (h : Jumps x i T p f) (late : T ≤ u)
    (first : run x u i = true)
    (covered : ∀ t, u ≤ t → t < u+d → run x t i = true → 0 < f t) :
    d ≤ total f u d := by
  induction d using Nat.strongRecOn generalizing u with
  | ind d ih =>
    by_cases z : d=0
    · omega
    have pos := covered u (by omega) (by omega) first
    by_cases over : d ≤ f u
    · rw [front _ (by omega)]
      omega
    have hit := (h.hit u late pos).2
    have c := ih (d-f u) (by omega) (by omega) hit
      (fun t lo hi => covered t (by omega) (by omega))
    have e := add f u (f u) (d-f u)
    rw [Nat.add_sub_of_le (by omega : f u ≤ d),front f pos] at e
    omega

private theorem Jumps.fresh (h : Jumps x i T p f)
    (late : T ≤ u) (on : run x u i = true)
    (fit : d ≤ p) (long : total f T p < d) :
    ∃ v, u ≤ v ∧ v < u+d ∧ run x v i = true ∧ f v = 0 := by
  apply Classical.byContradiction
  intro none
  have cost := h.cost (d:=d) late on (by
    intro t lo hi hit
    exact Nat.pos_of_ne_zero fun eq => none ⟨t,lo,hi,hit,eq⟩)
  have e := add f u d (p-d)
  rw [Nat.add_sub_of_le fit, rotate h.cyclic late] at e
  omega

private theorem Jumps.extend (h : Jumps x i T p f) (rep : Repeats x i T p)
    (pos : 0 < p) (late : T ≤ u) (on : run x u i = true) (free : f u = 0)
    (step : 0 < d) (hit : run x (u+d) i = true) :
    ∃ g, Jumps x i u p g ∧ total g u p = total f T p + d ∧
      total (used g) u p = total (used f) T p + 1 := by
  let g := fun t => if (t-u)%p = 0 then d else f t
  have head : g u = d := by simp [g]
  have rest (j : Nat) (lo : 0 < j) (hi : j < p) : g (u+j) = f (u+j) := by
    simp [g,show u+j-u=j by omega,Nat.mod_eq_of_lt hi,Nat.ne_of_gt lo]
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · intro t ht
    unfold g
    rw [show t+p-u = t-u+p by omega, Nat.add_mod_right,h.cyclic t (by omega)]
  · intro t ht
    unfold g
    split
    · rename_i eq
      intro _
      have off := Nat.mod_add_div (t-u) p
      have e : t = u+p*((t-u)/p) := by omega
      let j := (t-u)/p
      have e' : t = u+p*j := e
      rw [e',rep.mult _ late,show u+p*j+d=u+d+p*j by omega,rep.mult _ (by omega)]
      exact ⟨on,hit⟩
    · exact h.hit t (by omega)
  · have e := replace_first pos rest
    rw [rotate h.cyclic late,head,free] at e
    omega
  · have e := replace_first (f:=used f) (g:=used g) (u:=u) pos
      (fun j lo hi => by unfold used; rw [rest j lo hi])
    rw [h.count late,show used f u = 0 by simp [used,free],
      show used g u = 1 by simp [used,head,Nat.ne_of_gt step]] at e
    omega

private theorem select (edge : Edge x a) (rep : Repeats x i T p)
    (fit : span k ≤ p) :
    ∃ s f, T ≤ s ∧ Jumps x i s p f ∧ total f s p < span k ∧ total (used f) s p = k := by
  induction k with
  | zero =>
    have nil (n : Nat) : total (fun _ => 0) T n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [total, ih]
    exact ⟨T,fun _ => 0,by omega,⟨fun _ _ => rfl,by intros; contradiction⟩,
      by rw [nil]; decide,nil p⟩
  | succ k ih =>
    have pos := positive k
    rw [span] at fit ⊢
    obtain ⟨s,f,late,h,small,count⟩ := ih (by omega)
    have rep' : Repeats x i s p := fun t ht => rep t (by omega)
    obtain ⟨u,d,lo,le,hi,on,hit⟩ := high_distance edge (by omega) rep' (span k) pos
    obtain ⟨v,uv,vd,start,free⟩ := h.fresh lo on (by omega : d ≤ p) (by omega)
    have stop : run x (v+(u+d-v)) i = true := by rwa [Nat.add_sub_of_le (by omega : v ≤ u+d)]
    obtain ⟨g,next,cost,size⟩ := h.extend rep' (by omega) (by omega) start free
      (by omega : 0 < u+d-v) stop
    exact ⟨v,g,by omega,next,by omega,by omega⟩

private theorem Jumps.bounded (h : Jumps x i T p f) (n : Nat) :
    total (used f) T n ≤ weight x i true T n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,weight,used]
    split
    · omega
    · rename_i ne
      rw [decide_eq_true (h.hit (T+n) (by omega) (Nat.pos_of_ne_zero ne)).1]
      exact Nat.add_le_add_right ih _

/-- One distinct high start per distance scale and one more to close
the cycle. This result allows arbitrary transients and arbitrary right tails. -/
theorem many (edge : Edge x a) (rep : Repeats x i T p)
    (k : Nat) (fit : span k ≤ p) : k+1 ≤ weight x i true T p := by
  obtain ⟨s,f,late,h,cost,size⟩ := select edge rep fit
  have pos := positive k
  obtain ⟨u,lo,on⟩ := later_high edge i s
  obtain ⟨v,uv,_,hit,free⟩ := h.fresh lo on (Nat.le_refl p) (by omega)
  have rep' : Repeats x i s p := fun t ht => rep t (by omega)
  have last : run x (v+p) i = true := (rep' v (by omega)).trans hit
  obtain ⟨g,next,_,more⟩ := h.extend rep' (by omega) (by omega) hit free (by omega) last
  have enough := next.bounded p
  rwa [weight_period rep true (by omega), more, size] at enough

end Rule30.Center.Spacing

namespace Rule30.Center

theorem center_distinct_highs {T p : Nat} (rep : Repeats Counter.one 0 T p)
    (k : Nat) (fit : Spacing.span k ≤ p) : k+1 ≤ weight Counter.one 0 true T p :=
  Spacing.many single rep k fit

theorem center_span_bound {T p k : Nat} (rep : Repeats Counter.one 0 T p)
    (bound : weight Counter.one 0 true T p ≤ k) : p < Spacing.span k := by
  by_cases fit : Spacing.span k ≤ p
  · have := center_distinct_highs rep k fit
    omega
  omega

end Rule30.Center
