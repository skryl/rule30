import Rule30.PrizeLift
import Rule30.PrizePullback
import Rule30.CenterShield

/-!
A long zero interval can also isolate an arbitrary burst. The length
bound here is deliberately coarse. The only restriction on the burst
is that it begins with a high sample.
-/

namespace Rule30.Center.Burst

variable {x y : Row} {i : Int} {m u h t : Nat}

/-- Ticks spent building the alternating prefix. -/
def pad (m : Nat) := 9*(m+1) - (m+1)/5

/-- A high right neighbor this many ticks before the burst is
enough to protect one site from the entire burst. -/
def lead (m : Nat) := 7*(m/2+1)+2 - (m/2+1)/5

/-- The spatial period forced by lifting a hypothetical blank. -/
def states (m : Nat) := Blank.period (lead m+m)

/-- A blank interval of this length after an isolated burst is impossible. -/
def width (m : Nat) :=
  lead m+2*m + edgeWidth (states m) + states m + Blank.extra (lead m+m) + (lead m+m)

/-- Sufficient separation for any two bursts of length m. -/
def separation (m : Nat) := width m + pad m

/-- The rightmost 2m+3 cells of interest alternate from a leading one. -/
def Wall (x : Row) (i : Int) (m : Nat) :=
  ∀ j : Nat, j ≤ 2*m+2 → x (i+1+j) = decide (j%2=0)

/-- During a zero interval a high right neighbor stays high. The next
2m+2 cells therefore settle to an alternating prefix. -/
theorem build (zero : ∀ j < pad m, run x j i = false)
    (on : x (i+1) = true) : Wall (run x (pad m)) i m := by
  have high (k : Nat) (hk : k ≤ pad m) : run x k (i+1) = true :=
    stays (s:=0) on (by omega) (fun v _ hv => zero _ (by omega))
  intro j hj
  by_cases z : j=0
  · simpa [z] using high _ (Nat.le_refl _)
  let n := (j+1)/2
  have pair : j = 2*n-1 ∨ j = 2*n := by unfold n; omega
  rw [moving_pin_fast (fun k hk => high k (Nat.le_of_lt hk)) _ _ (n:=n)
    (by unfold n; omega) pair (show 9*n ≤ pad m + n/5 by unfold n pad; omega) (by omega)]
  simp [show j=2*n ↔ j%2=0 by unfold n; omega]

theorem Wall.inside (wall : Wall x i m)
    (t j : Nat) (l : t ≤ j) (r : j+t ≤ 2*m+2) :
    run x t (i+1+j) = decide (j%2=0) := by
  induction t generalizing j with
  | zero => exact wall j r
  | succ t ih =>
    rw [run,step,localRule, show i+1+↑j-1=i+1+↑(j-1) by omega,
        show i+1+↑j+1=i+1+↑(j+1) by omega, ih (j-1) (by omega) (by omega),
        ih j (by omega) (by omega), ih (j+1) (by omega) (by omega)]
    by_cases even : j%2=0
    · simp [even,show (j-1)%2≠0 by omega]
    · simp [even,show (j-1)%2=0 by omega,show (j+1)%2=0 by omega]

/-- At least one member of the middle pair cannot be erased by
m arbitrary inputs from the left. -/
theorem Wall.survivor (wall : Wall x i m) :
    run x m (i+1+↑(m+m%2)) = true := by
  rw [wall.inside _ _ (by omega) (by omega),decide_eq_true (by omega)]

/-- A rise into a blank right interval moves one step right per tick. -/
private theorem pulse_front (rise : x i = true)
    (off : ∀ j : Int, i < j → j ≤ i+2*m → x j = false) :
    run x m (i+m) = true := by
  have front (t : Nat) (le : t ≤ m) :
      run x t (i+t) = true ∧ ∀ j, i+t < j → j ≤ i+2*m-t → run x t j = false := by
    induction t with
    | zero => simpa [run] using And.intro rise off
    | succ t ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      rw [run]
      constructor
      · rw [step,show i+↑(t+1)-1=i+↑t by omega,a,b _ (by omega) (by omega),
          b _ (by omega) (by omega)]
        rfl
      · intro j lo hi
        rw [step,b _ (by omega) (by omega),b j (by omega) (by omega),b _ (by omega) (by omega)]
        rfl
  exact (front _ (Nat.le_refl _)).1

private theorem clear (off : ∀ j : Int, i < j → j ≤ i+t+2*m → x j = false)
    (zeros : ∀ k < t, run x k i = false) :
    ∀ j : Int, i < j → j ≤ i+2*m → run x t j = false := by
  have aux (u : Nat) (hu : u ≤ t) : ∀ j : Int, i < j →
      j ≤ i+t+2*m-u → run x u j = false := by
    induction u with
    | zero => simpa [run] using off
    | succ u ih =>
      intro j lo hi
      have h := ih (by omega)
      have left : run x u (j-1) = false := by
        by_cases touch : j-1=i
        · rw [touch,zeros _ (by omega)]
        exact h _ (by omega) (by omega)
      rw [run,step,left,h j lo (by omega),h _ (by omega) (by omega)]
      rfl
  intro j lo hi
  exact aux t (by omega) j lo (by omega)

private theorem pole_or_blank (lo : x (i+1) = false) {n : Nat} :
    (∃ b : Int, b ≤ i+n ∧ i+2 ≤ b ∧ x b = true ∧
      ∀ j, i < j → j < b → x j = false) ∨
    ∀ j, i < j → j ≤ i+n → x j = false := by
  induction n with
  | zero => exact Or.inr (by intro j hj hk; omega)
  | succ n ih =>
    rcases ih with ⟨b,hb,h⟩ | blank
    · exact .inl ⟨b,by omega,h⟩
    cases e : x (i+↑(n+1)) with
    | true =>
      have big : i+2 ≤ i+↑(n+1) := by
        by_cases z : n=0
        · simp [z,lo] at e
        omega
      exact .inl ⟨_,Int.le_refl _,big,e,fun j hj hk => blank _ hj (by omega)⟩
    | false =>
      right
      intro j lo hi
      by_cases eq : j=i+↑(n+1)
      · rwa [eq]
      exact blank _ lo (by omega)

private theorem old_pole {b : Int} (old : states m + 8 ≤ u)
    (pole : Pole (run x u) i b) (near : b ≤ i+↑(lead m+2*m))
    (quiet : ∀ t < u, run x t i = false ∧ run x t (i+1) = false)
    (off : ∀ j, i < j → j ≤ i+↑(width m) → run x (u+lead m+m) j = false) : False := by
  have left := pole.away
  apply no_spatial_after (p:=states m) (Blank.period_pos _) old pole quiet
  apply Blank.pullback (t:=lead m+m)
  intro j lo hi
  rw [← run_add,← Nat.add_assoc]
  apply off j (by omega)
  change j ≤ b+↑(edgeWidth (states m))+↑(lead m+m)+↑(Blank.extra (lead m+m))+↑(states m) at hi
  unfold width
  omega

private theorem survivor (low : ∀ t < lead m, run x t i = false)
    (first : x (i+1) = true) :
    run x (lead m+m) (i+1+↑(2*(m/2+1))) = true := by
  have high (t : Nat) (ht : t < lead m) : run x t (i+1) = true :=
    stays (s:=0) first (by omega) (fun u _ hu => low _ (by omega))
  have pin := moving_pin_fast high (lead m+m) (2*(m/2+1))
    (n:=m/2+1) (by omega) (Or.inr rfl) (by unfold lead;omega) (by omega)
  rwa [decide_eq_true rfl] at pin

/-- A burst beginning with a rise after a long interval of zeros
cannot leave a long blank interval immediately on its right. -/
theorem no_blank (pos : 0 < m) (old : states m + 8 ≤ u)
    (low : ∀ t < u+lead m, run x t i = false)
    (rise : run x (u+lead m) i = true)
    (off : ∀ j, i < j → j ≤ i+↑(width m) → run x (u+lead m+m) j = false) : False := by
  have tail (k : Nat) (hk : k < lead m) : run (run x u) k i = false := by
    rw [← run_add,low _ (by omega)]
  cases e : run x u (i+1) with
  | true =>
    have first := survivor tail e
    rw [← run_add,← Nat.add_assoc,off _ (by omega) (by unfold width; omega)] at first
    contradiction
  | false =>
    have quiet (v : Nat) (hv : v < u) : run x v i = false ∧ run x v (i+1) = false := by
      refine ⟨low _ (by omega),?_⟩
      cases eq : run x v (i+1) with
      | false => rfl
      | true =>
        have bad := stays eq (show v ≤ u by omega) (fun w _ hw => low _ (by omega))
        rw [e] at bad
        contradiction
    rcases pole_or_blank (n:=lead m+2*m) e with ⟨b,near,big,one,blank⟩|blank
    · have atU : run x u i = false := low _ (by unfold lead; omega)
      exact old_pole old ⟨big,one,by
        intro j hj hk
        by_cases touch : i=j
        · rwa [← touch]
        exact blank j (by omega) hk⟩ near quiet off
    · have init := clear (m:=m) (fun j hj hk => blank _ hj (by omega)) tail
      rw [← run_add] at init
      have high := pulse_front rise init
      rw [← run_add,off _ (by omega) (by unfold width; omega)] at high
      contradiction

/-- By the indicated deadline in the next gap, the right neighbor
has become high and stays there until the input next rises. -/
theorem latched (pos : 0 < m) (old : separation m ≤ h)
    (low : ∀ t < h, run x t i = false)
    (rise : run x h i = true)
    (after : ∀ t, h+m ≤ t → t < h+m+h → run x t i = false) :
    run x (h+m+width m) (i+1) = true := by
  apply Classical.byContradiction
  intro absent
  have zeros (t : Nat) (ht : t ≤ width m) :
      run (run x (h+m)) t i = false ∧ run (run x (h+m)) t (i+1) = false := by
    rw [← run_add]
    have enough : width m < h := by unfold separation pad at *; omega
    refine ⟨after _ (by omega) (by omega),?_⟩
    cases on : run x (h+m+t) (i+1) with
    | false => rfl
    | true => exact False.elim (absent (stays on (by omega)
        (fun u hu hv => after _ (by omega) (by omega))))
  have hd : h-lead m + lead m = h := by unfold separation pad at old; unfold lead; omega
  have large : states m + 8 ≤ h-lead m := by
    unfold separation width pad at old
    unfold lead
    omega
  apply no_blank pos large
  · rwa [hd]
  · rwa [hd]
  · intro j hj hk
    rw [hd]
    exact Plan.ShortAlarm.blank _ zeros j (by omega) (by omega)

/-- The gap after the burst therefore prepares a common prefix at
the next rise, independent of all initial conditions to its right. -/
theorem rebuilt (pos : 0 < m) (old : separation m ≤ h)
    (low : ∀ t < h, run x t i = false)
    (rise : run x h i = true)
    (after : ∀ t, h+m ≤ t → t < h+m+h → run x t i = false) :
    Wall (run x (h+m+h)) i m := by
  have on := latched pos old low rise after
  unfold separation at old
  let v := h+m+h-pad m
  have eq : h+m+h = v+pad m := by unfold v; omega
  have bound : h+m+width m ≤ v := by unfold v; omega
  rw [eq,run_add]
  apply build
  · intro j hj
    rw [← run_add]
    exact after _ (by omega) (by omega)
  · exact stays on bound (fun u hu hv => after _ (by omega) (by omega))

/-- Once the walls are prepared, equal subsequent inputs guarantee
the same first neighbor over the whole burst and the ensuing gap. -/
theorem compare (a : Wall x i m) (b : Wall y i m)
    (input : ∀ t, run x t i = run y t i)
    (after : ∀ t, m ≤ t → t < m+h → run x t i = false)
    (time : u < m+h) : run x u (i+1) = run y u (i+1) := by
  by_cases short : u ≤ 2*m+2
  · have same (t j : Nat) (bound : t+j ≤ 2*m+2) :
        run x t (i+1+j) = run y t (i+1+j) := by
      induction t generalizing j with
      | zero => exact (a j (by omega)).trans (b j (by omega)).symm
      | succ t ih =>
        have left : run x t (i+1+j-1) = run y t (i+1+j-1) := by
          by_cases z : j=0
          · simpa [z] using input t
          rw [show i+1+↑j-1=i+1+↑(j-1) by omega,ih _ (by omega)]
        rw [run,run,step,step,left,show i+1+↑j+1=i+1+↑(j+1) by omega,
          ih j (by omega), ih (j+1) (by omega)]
    simpa using same u 0 (by omega)
  have lit (z : Row) (wall : Wall z i m)
      (off : ∀ t, m ≤ t → t < m+h → run z t i = false) :
      run z u (i+1) = true := by
    apply Classical.byContradiction
    intro dark
    have pair (t : Nat) (ht : t ≤ m+1) :
        run (run z m) t i = false ∧ run (run z m) t (i+1) = false := by
      rw [← run_add]
      refine ⟨off _ (by omega) (by omega),?_⟩
      cases on : run z (m+t) (i+1) with
      | false => rfl
      | true => exact False.elim (dark (stays on (by omega)
          (fun v hv hw => off _ (by omega) (by omega))))
    have conflict := Plan.ShortAlarm.blank _ pair (i+1+↑(m+m%2)) (by omega) (by omega)
    rw [wall.survivor] at conflict
    contradiction
  rw [lit x a after,lit y b (by
    intro t ht hv
    rw [← input t,after _ ht hv])]

theorem cycle (pos : 0 < m) (old : separation m ≤ h)
    (rep : ∀ u, run x (u+(h+m)) i = run x u i)
    (low : ∀ t < h, run x t i = false)
    (rise : run x h i = true)
    (time : u < m+h) :
    run x (h+m+h+u+(h+m)) (i+1) = run x (h+m+h+u) (i+1) := by
  let p := h+m
  have before (v : Nat) (hv : v < h) : run x (p+v) i = false := by
    rw [Nat.add_comm p,rep,low _ hv]
  have gap (v : Nat) (lo : p ≤ v) (hi : v < p+h) : run x v i = false := by
    have g := before (v-p) (by omega)
    rwa [Nat.add_sub_of_le lo] at g
  have wall := rebuilt pos old low rise gap
  have other : Wall (run (run x p) (h+m+h)) i m := by
    apply rebuilt pos old
    · intro t ht; rw [← run_add,before t ht]
    · rw [← run_add,Nat.add_comm p,rep,rise]
    · intro t ht hv
      rw [← run_add,Nat.add_comm p,rep,gap _ ht hv]
  have eq := compare (h:=h) wall other (by
    intro t
    rw [← run_add,← run_add,← run_add,Nat.add_comm p (h+m+h+t),rep]) (by
    intro t ht hv
    rw [← run_add, show h+m+h+t = h+t+(h+m) by omega,rep]
    exact gap _ (by unfold p; omega) (by unfold p; omega)) time
  rw [← run_add,← run_add,← run_add,Nat.add_comm p (h+m+h+u)] at eq
  exact eq.symm


end Rule30.Center.Burst

namespace Rule30.Center

variable {x : Row} {a i : Int} {s h m T : Nat}

/-- Any nonempty word beginning with one, of arbitrary length m,
is excluded as the nonblank part of an eventual period if the
separating gap reaches the explicit bound. -/
theorem no_sparse_burst (edge : Edge x a) (pos : 0 < m)
    (rep : Repeats x i T (h+m)) (late : T ≤ s)
    (low : Holds x i s h false) (rise : run x (s+h) i = true)
    (old : Burst.separation m ≤ h) : False := by
  let p := h+m
  have hp : 0 < h+m := by omega
  apply no_pair (T:=s+p+h) (i:=i) edge hp (fun t ht => rep _ (by omega))
  intro t ht
  by_cases eq : run x (t+(h+m)) (i-1) = run x t (i-1)
  · exact eq
  obtain ⟨_,ne⟩ := leak rep (by omega) eq
  let k := (t-(s+p+h))/p
  let u := (t-(s+p+h))%p
  let v := s+p*k
  have ub : u < m+h := by
    rw [Nat.add_comm]
    exact Nat.mod_lt _ hp
  have split : v+(h+m+h+u)=t := by
    have e := Nat.mod_add_div (t-(s+p+h)) p
    unfold v u k
    omega
  have same (r : Nat) : run x (v+r) i = run x (s+r) i := by
    rw [show v+r=s+r+(h+m)*k by unfold v p; omega,rep.mult _ (by omega)]
  have ans := Burst.cycle (x:=run x v) (i:=i) pos old (by
    intro r
    rw [← run_add,← run_add,← Nat.add_assoc,rep _ (by unfold v; omega)])
    (fun r hr => by rw [← run_add,same,low _ hr]) (by rw [← run_add,same,rise]) ub
  rw [← run_add,← run_add,← Nat.add_assoc,split] at ans
  exact False.elim (ne ans)

theorem center_sparse_burst (pos : 0 < m)
    (rep : Repeats Counter.one 0 T (h+m)) (late : T ≤ s)
    (low : Holds Counter.one 0 s h false) (rise : run Counter.one (s+h) 0 = true)
    (old : Burst.separation m ≤ h) : False :=
  no_sparse_burst single pos rep late low rise old

end Rule30.Center
