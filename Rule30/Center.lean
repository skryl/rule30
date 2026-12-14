import Rule30.Counter
import Rule30.Plan.Pinned

/-!
Necessary conditions on any putative eventually periodic single column
of Rule 30. A long high run resets its two right neighbors, preventing
ambiguity about the left neighbor over the entire following zero run.
-/

namespace Rule30.Center
open Plan.Pinned

/-- A leftmost black cell, with no assumption on the right half-line. -/
def Edge (x : Row) (a : Int) := x a = true ∧ ∀ i < a, x i = false

def Repeats (x : Row) (i : Int) (T p : Nat) :=
  ∀ t ≥ T, run x (t+p) i = run x t i

variable {x y : Row} {a i : Int} {T p : Nat}

theorem single : Edge Counter.one 0 :=
  ⟨by decide,fun j hj => by simp [Counter.one,show j ≠ 0 by omega]⟩

theorem Edge.after (e : Edge x a) (t : Nat) : Edge (run x t) (a - t) := by
  induction t with
  | zero => simpa [run] using e
  | succ t ih =>
    rw [run,show a-↑(t+1) = a-↑t-1 by omega]
    constructor
    · simp [step,localRule,ih.1,ih.2 _ (show a-↑t-1 < a-↑t by omega),
        ih.2 _ (show a-↑t-1-1 < a-↑t by omega)]
    · intro j hj
      simp [step,localRule,ih.2 _ (show j < a-↑t by omega),
        ih.2 _ (show j-1 < a-↑t by omega),ih.2 _ (show j+1 < a-↑t by omega)]

/-- Two adjacent traces of length n+1 determine n+2 initial bits. -/
theorem recover {n : Nat}
    (agree : ∀ t ≤ n, run x t i = run y t i ∧ run x t (i-1) = run y t (i-1)) :
    x (i-1-n) = y (i-1-n) := by
  induction n generalizing i with
  | zero => simpa [run] using (agree 0 (by omega)).2
  | succ n ih =>
    rw [show i-1-↑(n+1) = i-1-1-↑n by omega]
    apply ih (i:=i-1)
    intro t ht
    obtain ⟨e,f⟩ := agree t (by omega)
    have g := (agree (t+1) (by omega)).2
    simp only [run, step, localRule, Int.sub_add_cancel, e, f, Bool.xor_left_inj] at g
    exact ⟨f,g⟩

/-- A quantitative form of the adjacent-column obstruction. Under a
period-p hypothesis the left neighbor has to break period p by a deadline. -/
theorem conflict (edge : Edge x a) (pPos : 0 < p)
    (rep : Repeats x i T p) (s : Nat) (hs : T ≤ s) (near : a-↑(s+p) < i) :
    ∃ t : Nat, s ≤ t ∧ t ≤ s+(i-1-(a-↑(s+p))).toNat ∧
      run x (t+p) (i-1) ≠ run x t (i-1) := by
  apply Classical.byContradiction
  intro no
  let n := (i-1-(a-↑(s+p))).toNat
  have left (t : Nat) (ht : t ≤ n) :
      run x (s+t+p) (i-1) = run x (s+t) (i-1) := by
    exact Classical.byContradiction fun ne => no ⟨s+t,by omega,by unfold n at ht; omega,ne⟩
  have eq : run x (s+p) (i-1-n) = run x s (i-1-n) := by
    apply recover
    intro t ht
    rw [← run_add, ← run_add,show s+p+t = s+t+p by omega]
    exact ⟨rep (s+t) (by omega),left t ht⟩
  rw [show i-1-↑n = a-↑(s+p) by unfold n; omega,
    (edge.after (s+p)).1,(edge.after s).2 _ (by omega)] at eq
  contradiction

theorem no_pair (edge : Edge x a) (pPos : 0 < p) (rep : Repeats x i T p)
    (other : Repeats x (i-1) T p) : False := by
  obtain ⟨t,lo,_,ne⟩ := conflict edge pPos rep (T+(a-i).toNat) (by omega) (by omega)
  exact ne (other t (by omega))

/-- The center acts as a prescribed boundary condition for the right ray. -/
theorem force_right (h : ∀ j > i, x j = y j) (t : Nat)
    (input : ∀ s < t, run x s i = run y s i) :
    ∀ j > i, run x t j = run y t j := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have same := ih fun s hs => input s (by omega)
    intro j hj
    have left : run x t (j-1) = run y t (j-1) := by
      by_cases near : j-1 = i
      · rw [near,input t (by omega)]
      exact same _ (by omega)
    rw [run,run,step,step,left,same _ hj,same _ (show i < j+1 by omega)]

/-- The right-hand synchronization theorem for a finite pulse of ones.
The site at the end of the pulse may already have turned off. -/
theorem reset (s : Nat) (pulse : ∀ t < 9, run x (s+t) i = true) :
    run x (s+9) (i+1) = false ∧ run x (s+9) (i+2) = true := by
  let y : Row := fun j => if j ≤ i then decide ((i-j)%2=0) else run x s j
  have alt : Alternating y i := by
    constructor
    · simp [y]
    intro j hj
    simp only [y,if_pos hj,if_pos (show j-1 ≤ i by omega)]
    by_cases e : (i-j)%2 = 0
    · simp [e,show (i-(j-1))%2 ≠ 0 by omega]
    · simp [e,show (i-(j-1))%2 = 0 by omega]
  have high := pin_of_alternating alt
  have same := force_right (x:=run x s) (y:=y) (i:=i)
    (fun j hj => by simp [y,show ¬j ≤ i by omega]) 9
    (fun t ht => by rw [← run_add,pulse t ht,high t])
  rw [run_add,same _ (by omega),same _ (by omega)]
  exact nine high

/-- A fall is covered if the preceding nine samples are all high. -/
def Covered (x : Row) (i : Int) (t : Nat) :=
  ∃ s : Nat, t = s+9 ∧ ∀ j < 9, run x (s+j) i = true

/-- If a fall has been covered, the right neighbor is low on the
fall and high on every subsequent zero before the next rise. -/
theorem latch (s : Nat) (c : Covered x i s) (n : Nat)
    (low : ∀ k < n, run x (s+k) i = false) :
    run x (s+n) (i+1) = decide (0 < n) := by
  obtain ⟨u,hs,pulse⟩ := c
  have pin := reset u pulse
  rw [← hs] at pin
  induction n with
  | zero => simpa using pin.1
  | succ n ih =>
    rw [← Nat.add_assoc,run,step,localRule,Int.add_sub_cancel,
      low n (by omega),ih (fun k hk => low k (by omega))]
    cases n with
    | zero => simpa [Int.add_assoc] using pin.2
    | succ n => simp

/-- Differences at the left neighbor of two equal center traces can
occur only on zero samples, when the right neighbors differ as well. -/
theorem leak (rep : Repeats x i T p) {t : Nat} (ht : T ≤ t)
    (ne : run x (t+p) (i-1) ≠ run x t (i-1)) :
    run x t i = false ∧ run x (t+p) (i+1) ≠ run x t (i+1) := by
  have eq := rep (t+1) (by omega)
  rw [show t+1+p = t+p+1 by omega,run,run,step,step,localRule,localRule,rep t ht] at eq
  cases h : run x t i with
  | false =>
    refine ⟨rfl,fun same => ne ?_⟩
    simpa [h,same] using eq
  | true => exact False.elim (ne (by simpa [h] using eq))

theorem later_high (edge : Edge x a) (i : Int) (s : Nat) :
    ∃ t ≥ s, run x t i = true := by
  apply Classical.byContradiction
  intro none
  have low (t : Nat) (ht : s ≤ t) : run x t i = false := by
    cases h : run x t i with
    | false => rfl
    | true => exact False.elim (none ⟨t,ht,h⟩)
  by_cases existsRight : ∃ t ≥ s, run x t (i+1) = true
  · obtain ⟨t,ht,one⟩ := existsRight
    have latch (k : Nat) : run x (t+k) (i+1) = true := by
      induction k with
      | zero => exact one
      | succ k ih =>
        rw [← Nat.add_assoc,run,step,localRule,Int.add_sub_cancel,low _ (by omega),ih]
        rfl
    have hi (u : Nat) (hu : t ≤ u) : run x u (i+1) = true :=
      by simpa [Nat.add_sub_of_le hu] using latch (u-t)
    apply no_pair (i:=i+1) (T:=t) (p:=1) edge (by decide)
    · intro u hu; rw [hi _ (by omega),hi _ hu]
    · intro u hu; rw [Int.add_sub_cancel,low _ (by omega),low _ (by omega)]
  · have right (t : Nat) (ht : s ≤ t) : run x t (i+1) = false := by
      cases h : run x t (i+1) with
      | false => rfl
      | true => exact False.elim (existsRight ⟨t,ht,h⟩)
    apply no_pair (i:=i+1) (T:=s) (p:=1) edge (by decide)
    · intro t ht; rw [right _ (by omega),right _ ht]
    · intro t ht; rw [Int.add_sub_cancel,low _ (by omega),low _ ht]

private theorem last_high {r t : Nat} (start : run x r i = true)
    (le : r ≤ t) (stop : run x t i = false) :
    ∃ u, r ≤ u ∧ u < t ∧ run x u i = true ∧
      ∀ v : Nat, u < v → v ≤ t → run x v i = false := by
  induction t with
  | zero =>
    obtain rfl : r = 0 := by omega
    rw [start] at stop
    contradiction
  | succ t ih =>
    cases h : run x t i with
    | true =>
      refine ⟨t,?_,by omega,h,?_⟩
      · by_cases e : r=t+1
        · rw [e,stop] at start
          contradiction
        omega
      · intro v lo hi
        rwa [show v = t+1 by omega]
    | false =>
      have far : r ≤ t := by
        by_cases e : r=t+1
        · rw [e,stop] at start
          contradiction
        omega
      obtain ⟨u,lo,hi,one,zeros⟩ := ih far h
      refine ⟨u,lo,by omega,one,?_⟩
      intro v va vb
      by_cases e : v = t+1
      · rwa [e]
      exact zeros _ va (by omega)

/-- A short run consists of one to eight high samples bounded by two lows. -/
def Short (x : Row) (i : Int) (s k : Nat) :=
  1 ≤ k ∧ k ≤ 8 ∧ run x s i = false ∧
    (∀ j < k, run x (s+1+j) i = true) ∧ run x (s+1+k) i = false

private theorem short_of_miss {u : Nat} (late : 9 ≤ u)
    (one : run x u i = true) (zero : run x (u+1) i = false)
    (miss : ¬Covered x i (u+1)) :
    ∃ s k, u-8 ≤ s ∧ u=s+k ∧ Short x i s k := by
  have witness : ∃ d : Nat, d ≤ 8 ∧ run x (u-d) i = false := by
    apply Classical.byContradiction
    intro none
    apply miss
    refine ⟨u-8,by omega,?_⟩
    intro j hj
    cases h : run x (u-8+j) i with
    | false => exact False.elim (none ⟨8-j,by omega,by rwa [show u-(8-j) = u-8+j by omega]⟩)
    | true => rfl
  have smallest (n : Nat) (h : n ≤ 8) (z : run x (u-n) i = false) :
      ∃ k, k ≤ 8 ∧ run x (u-k) i = false ∧ ∀ d < k, run x (u-d) i = true := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases some : ∃ d < n, run x (u-d) i = false
      · obtain ⟨d,hd,hz⟩ := some
        exact ih d hd (by omega) hz
      refine ⟨n,h,z,?_⟩
      intro d hd
      cases e : run x (u-d) i with
      | false => exact False.elim (some ⟨d,hd,e⟩)
      | true => rfl
  obtain ⟨n,e,z⟩ := witness
  obtain ⟨k,hi,low,rest⟩ := smallest n e z
  have pos : 1 ≤ k := by
    by_cases nil : k = 0
    · rw [nil, Nat.sub_zero, one] at low; contradiction
    omega
  refine ⟨u-k,k,by omega,by omega,pos,hi,low,?_,?_⟩
  · intro j hj
    rw [show u-k+1+j = u-(k-1-j) by omega]
    exact rest _ (by omega)
  · rwa [show u-k+1+k = u+1 by omega]

/-- Any eventual period requires arbitrarily late occurrences of at
least one word 0·1^k·0 for 1 ≤ k ≤ 8. The preperiod is unrestricted. -/
theorem short_runs (edge : Edge x a) (pPos : 0 < p)
    (rep : Repeats x i T p) (b : Nat) :
    ∃ s k, b ≤ s ∧ Short x i s k := by
  obtain ⟨r,hr,high⟩ := later_high edge i (T+b+9+(a-i).toNat)
  obtain ⟨t,ht,_,ne⟩ := conflict edge pPos rep r (by omega) (by omega)
  obtain ⟨low,neq⟩ := leak rep (by omega) ne
  obtain ⟨u,ur,ut,one,zeros⟩ := last_high high ht low
  have miss : ¬Covered x i (u+1) := by
    rintro ⟨s,hs,h⟩
    have c : Covered x i (u+1) := ⟨s,hs,h⟩
    have cp : Covered x i (u+1+p) := by
      refine ⟨s+p,by omega,?_⟩
      intro j hj
      rw [show s+p+j = s+j+p by omega,rep _ (by omega),h _ hj]
    let k := t-(u+1)
    have z := latch (u+1) c k (fun d hd => zeros _ (by omega) (by unfold k at hd; omega))
    have zp := latch (u+1+p) cp k (by
      intro d hd
      rw [show u+1+p+d = u+1+d+p by omega,rep _ (by omega)]
      exact zeros _ (by omega) (by unfold k at hd; omega))
    apply neq
    rw [show u+1+p+k = t+p by unfold k; omega] at zp
    rw [show u+1+k = t by unfold k; omega] at z
    exact zp.trans z.symm
  obtain ⟨s,k,lo,_,word⟩ := short_of_miss (by omega) one (zeros _ (by omega) (by omega)) miss
  exact ⟨s,k,by omega,word⟩

/-- Specialization to Wolfram's standard central column. -/
theorem center_short (pPos : 0 < p) (rep : Repeats Counter.one 0 T p) (b : Nat) :
    ∃ s k, b ≤ s ∧ Short Counter.one 0 s k :=
  short_runs single pPos rep b

end Rule30.Center
