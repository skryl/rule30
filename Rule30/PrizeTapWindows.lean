import Rule30.PrizeWindows

/-!
The moving clocks give markers arbitrarily far inside the left edge.
After the tap is ready, its predecessor stays low and its successor
latches high. Every later row contains an equal pair straddling one
side of the tap, regardless of the phase. The occurrence windows can
therefore be measured from a tap instead of the initial edge.
-/

namespace Rule30.Prize.TapWindows
open Carrier Clock Center

variable {x : Row} {p k s q t : Nat} {i : Int}

/-- By this tick the tap has been high at least once since its guard settled. -/
def live (p k : Nat) := (k-1)*p+p+1

private theorem latch (h : Tap x p k) (ht : (k-1)*p ≤ t) :
    ray x (t+1) (k+1) = (ray x t k || ray x t (k+1)) := by
  rw [advance, show (k : Int)+1-2 = k-1 by omega, Int.add_sub_cancel, h.guard ht]
  simp [localRule]

private theorem choose (h : Tap x p k) (late : (k-1)*p ≤ t) (v : Bool) :
    ∃ u, t ≤ u ∧ u ≤ t+p ∧ ray x u k = v := by
  by_cases b : ray x t k = v
  · exact ⟨t, by omega, by omega, b⟩
  refine ⟨t+p, by omega, by omega, ?_⟩
  rw [h.flip t late]
  exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ b

/-- One moving site past the tap is permanently high. -/
theorem permanent (h : Tap x p k) (late : live p k ≤ t) :
    ray x t (k+1) = true := by
  let a := (k-1)*p
  obtain ⟨u,lo,hi,high⟩ := choose h (show (k-1)*p ≤ a from Nat.le_refl _) true
  have stays (v : Nat) (hv : u < v) : ray x v (k+1) = true := by
    induction v with
    | zero => omega
    | succ v ih =>
      rw [latch h (show (k-1)*p ≤ v by unfold a at *; omega)]
      by_cases eq : u = v
      · simp [← eq, high]
      · simp [ih (by omega)]
  exact stays t (by unfold live at late; unfold a at *; omega)

/-- The following site carries the complemented tap, delayed by one tick. -/
theorem echo (h : Tap x p k) (late : live p k ≤ t) :
    ray x (t+1) (k+2) = !ray x t k := by
  rw [advance, Int.add_sub_cancel, show (k : Int)+2-1 = k+1 by omega, permanent h late]
  simp [localRule]

/-- Distinct taps have at least four intervening sites. The argument
uses the guard of the later tap and both phases of the earlier tap. -/
theorem spacing {l : Nat} (a : Tap x p k) (b : Tap x q l) (ord : k < l) :
    k+5 ≤ l := by
  let T := live p k + (l-1)*q
  have late : live p k ≤ T := by unfold T; omega
  have old : (l-1)*q ≤ T := by unfold T; omega
  obtain ⟨u,hu,_,high⟩ := choose a (show (k-1)*p ≤ T by unfold live at late;omega) true
  obtain ⟨v,hv,_,low⟩ := choose a (show (k-1)*p ≤ T by unfold live at late;omega) false
  apply Nat.le_of_not_lt
  intro short
  rcases show l=k+1 ∨ l=k+2 ∨ l=k+3 ∨ l=k+4 by omega with e | e | e | e
  · have off := b.guard (show (l-1)*q ≤ u by omega)
    rw [show (l : Int)-1 = k by omega, high] at off
    contradiction
  · have off := b.guard (show (l-1)*q ≤ T by omega)
    rw [show (l : Int)-1 = k+1 by omega, permanent a late] at off
    contradiction
  · have off := b.guard (show (l-1)*q ≤ v+1 by omega)
    rw [show (l : Int)-1 = k+2 by omega, echo a (by omega), low] at off
    contradiction
  · have first := b.guard (show (l-1)*q ≤ u+1 by omega)
    have next := b.guard (show (l-1)*q ≤ u+1+1 by omega)
    rw [show (l : Int)-1 = k+3 by omega] at first next
    rw [advance, show (k : Int)+3-2 = k+1 by omega, show (k : Int)+3-1 = k+2 by omega,
      permanent a (by omega), echo a (by omega), first, high] at next
    contradiction

/-- A low site and a high site with one arbitrary bit between them.
The center of a marker need not be a tap. -/
structure Marker (x : Row) (k start : Nat) : Prop where
  low : ∀ {t}, start ≤ t → ray x t (k-1 : Int) = false
  high : ∀ {t}, start ≤ t → ray x t (k+1) = true

theorem marker (h : Tap x p k) : Marker x k (live p k) :=
  ⟨fun late => h.guard (by unfold live at late; omega), fun late => permanent h late⟩

variable {start : Nat}

theorem Marker.flank (h : Marker x k start) (late : start ≤ t) :
    ∃ j : Int, (k : Int)-t-1 ≤ j ∧ j ≤ (k : Int)-t ∧ run x t j = run x t (j+1) := by
  cases b : ray x t k with
  | true =>
    refine ⟨(k : Int)-t, by omega, by omega, ?_⟩
    rw [show (k : Int)-t+1 = (k : Int)+1-t by omega]
    exact b.trans (h.high late).symm
  | false =>
    refine ⟨(k : Int)-t-1, by omega, by omega, ?_⟩
    rw [Int.sub_add_cancel, show (k : Int)-t-1 = (k : Int)-1-t by omega]
    exact (h.low late).trans b.symm

/-- In physical coordinates the equal pair starts at the tap or just before it. -/
theorem flank (h : Tap x p k) (late : live p k ≤ t) :
    ∃ j : Int, (k : Int)-t-1 ≤ j ∧ j ≤ (k : Int)-t ∧ run x t j = run x t (j+1) :=
  (marker h).flank late

private theorem zero (h : Marker x k start) (near : (q : Int) = s+i-k)
    (pos : 0 < q) (late : start + (q-1)/5 ≤ s) :
    ∃ d : Nat, 5*d ≤ 3*q+15 ∧ run x (s+d) i = false := by
  let m := (q-1)/5
  let d := q+1-2*m
  obtain ⟨j,lo,hi,equal⟩ := h.flank (show start ≤ s-m by unfold m; omega)
  apply Classical.byContradiction
  intro no
  apply Windows.pair_limit (s:=s) (k:=m) (d:=d) (i:=i) equal _
    (by unfold m;omega) (by unfold d m at *;omega) (by unfold m at *;omega)
  intro u hu
  cases b : run x (s+u) i with
  | true => rfl
  | false => exact False.elim (no ⟨u,by unfold d m at *;omega,b⟩)

private theorem one (h : Marker x k start) (near : (q : Int) = s+i-k)
    (pos : 0 < q) (late : start + (q-1)/5 ≤ s) :
    ∃ d : Nat, 5*d ≤ 11*q+10 ∧ run x (s+d) i = true := by
  apply Classical.byContradiction
  intro no
  have low (u : Nat) (lo : s ≤ u) (hi : 5*(u-s) ≤ 11*q+10) : run x u i = false := by
    cases b : run x u i with
    | false => rfl
    | true => exact False.elim (no ⟨u-s,hi,by rwa [Nat.add_sub_of_le lo]⟩)
  let a := s+(q-1)
  have high : run x a (i+1) = true := by
    cases b : run x a (i+1) with
    | true => rfl
    | false =>
      have blank (u : Nat) (hu : u ≤ q-1) :
          run (run x s) u i = false ∧ run (run x s) u (i+1) = false := by
        rw [← run_add]
        refine ⟨low _ (by omega) (by omega), ?_⟩
        cases e : run x (s+u) (i+1) with
        | false => rfl
        | true =>
          have bad := stays e (show s+u ≤ a by unfold a; omega)
            (fun v l r => low v (by omega) (by unfold a at *; omega))
          exact False.elim (Bool.false_ne_true (b.symm.trans bad))
      have off := Plan.ShortAlarm.blank (q-1) blank ((k : Int)+1-s) (by omega) (by omega)
      exact False.elim (Bool.false_ne_true (off.symm.trans (h.high (by omega))))
  have fits : (2*q-1)/5 < q := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr (by omega)
  obtain ⟨d,bound,off⟩ := zero (s:=a) (i:=i+1) (q:=2*q) h
    (by unfold a;omega) (by omega) (by unfold a;omega)
  have bad := stays high (show a ≤ a+d by omega)
    (fun v l r => low v (by unfold a at *; omega) (by unfold a at *; omega))
  exact Bool.false_ne_true (off.symm.trans bad)

/-- The waiting-time bounds use only the marker's two permanent sites. -/
theorem Marker.window (h : Marker x k start) (near : (q : Int) = s+i-k)
    (pos : 0 < q) (late : start + (q-1)/5 ≤ s) (v : Bool) :
    ∃ d : Nat, 5*d ≤ (if v then 11*q+10 else 3*q+15) ∧ run x (s+d) i = v := by
  cases v with
  | true => exact one h near pos late
  | false => exact zero h near pos late

/-- A fixed column q sites to the right of a sufficiently old tap at
time s must display the requested color within this many further ticks. -/
theorem window (h : Tap x p k) (near : (q : Int) = s+i-k)
    (pos : 0 < q) (late : live p k + (q-1)/5 ≤ s) (v : Bool) :
    ∃ d : Nat, 5*d ≤ (if v then 11*q+10 else 3*q+15) ∧ run x (s+d) i = v :=
  (marker h).window near pos late v

theorem far_tap (root : Root x) (n : Nat) : ∃ k, Tap x (2^n) k ∧ 5*n < k := by
  induction n with
  | zero =>
    obtain ⟨k,h⟩ := root.clocks (show 0 < 2^0 by decide)
    exact ⟨k,h,h.pos⟩
  | succ n ih =>
    obtain ⟨j,a,l⟩ := ih
    obtain ⟨k,b⟩ := root.clocks (show 0 < 2^(n+1) from Nat.pow_pos (by decide))
    have lt := a.before b (by rw [← Nat.mul_two, ← Nat.pow_succ]; exact Nat.dvd_refl _)
    have gap := spacing a b lt
    exact ⟨k,b,by omega⟩

/-- Every fixed additive saving eventually holds, at every fixed site.
The statement makes no improvement to the multiplicative constants. -/
theorem saving (root : Root x) (i : Int) (b : Nat) :
    ∃ S : Nat, ∀ s ≥ S, ∀ v : Bool, ∃ t ≥ s,
      5*(t+b) ≤ (if v then 16 else 8)*s ∧ run x t i = v := by
  let a := (i.natAbs+2*b+9)/5
  obtain ⟨k,h,far⟩ := far_tap root a
  unfold a at far
  refine ⟨2*live (2^a) k + k + i.natAbs + 1, fun s hs v => ?_⟩
  let q := ((s : Int)+i-k).toNat
  obtain ⟨d,dl,bit⟩ := window (q:=q) (s:=s) (i:=i) h
    (by unfold q; omega) (by unfold q; omega) (by unfold q; omega) v
  refine ⟨s+d, by omega, ?_, bit⟩
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> unfold q at dl <;> omega

theorem center_saving (b : Nat) :
    ∃ S : Nat, ∀ s ≥ S, ∀ v : Bool, ∃ t ≥ s,
      5*(t+b) ≤ (if v then 16 else 8)*s ∧ run Counter.one t 0 = v :=
  saving Counter.root 0 b

/-- A conservative, explicit threshold uniform over all right exteriors.
Here Clock.bound p is 2^(2p). Known tap positions give earlier thresholds. -/
def onset (p : Nat) := 2 * (bound p * p + 1) + bound p + 1

theorem explicit_saving (root : Root x) (n : Nat) (late : onset (2^(n+1)) ≤ s)
    (v : Bool) : ∃ t ≥ s,
    5*(t + if v then 11*(n+1) else 3*n) ≤ (if v then 16 else 8)*s ∧ run x t 0 = v := by
  obtain ⟨k,h,far⟩ := far_tap root (n+1)
  have near := h.le
  have hi : live (2^(n+1)) k ≤ bound (2^(n+1)) * 2^(n+1) + 1 := by
    rw [live, ← Nat.succ_mul, show (k-1).succ = k by omega]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ near) _
  unfold onset at late
  obtain ⟨d,dl,bit⟩ := window (q:=s-k) (s:=s) (i:=0) h
    (by omega) (by omega) (by omega) v
  refine ⟨s+d,by omega,?_,bit⟩
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

end Rule30.Prize.TapWindows
