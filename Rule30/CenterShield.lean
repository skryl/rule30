import Rule30.PrizePin

/-!
Long constant blocks in candidate periodic traces. A block of ones
creates a stationary checkerboard to its right. Although the block ends,
the last disturbance from its left can move only one site per tick.
-/

namespace Rule30.Center

variable {x y : Row} {i a : Int} {s p T h n : Nat}

/-- The cells at distance j cannot yet observe that two otherwise
identical boundary histories after h ticks have diverged. -/
theorem shield_until (same : ∀ j > i, x j = y j)
    (input : ∀ t < h, run x t i = run y t i)
    (u : Nat) (j : Int) (right : i < j) (early : (u:Int) < h+(j-i)) :
    run x u j = run y u j := by
  induction u generalizing j with
  | zero => exact same j right
  | succ u ih =>
    have left : run x u (j-1) = run y u (j-1) := by
      by_cases near : j-1 = i
      · rw [near,input u (by omega)]
      exact ih _ (by omega) (by omega)
    rw [run,run,step,step,left,ih _ right (by omega),ih (j+1) (by omega) (by omega)]

/-- The pinning bound continues one tick per site past the end of the
high pulse, since a change of input has not yet reached that site. -/
theorem moving_pin_fast (pulse : ∀ k < h, run x k i = true)
    (u j : Nat) (pos : 0 < n) (pair : j=2*n-1 ∨ j=2*n)
    (ready : 9*n ≤ u + n/5) (early : u < h+j) :
    run x u (i+j) = decide (j=2*n) := by
  let y : Row := fun k => if k ≤ i then decide ((i-k)%2=0) else x k
  have alt : Plan.Pinned.Alternating y i := by
    constructor
    · simp [y]
    intro j hj
    simp only [y,if_pos hj,if_pos (show j-1 ≤ i by omega)]
    by_cases e : (i-j)%2 = 0
    · simp [e,show (i-(j-1))%2 ≠ 0 by omega]
    · simp [e,show (i-(j-1))%2 = 0 by omega]
  have high := Plan.Pinned.pin_of_alternating alt
  have eq := shield_until (x:=x) (y:=y) (i:=i) (h:=h)
    (fun k hk => by simp [y,show ¬ k ≤ i by omega])
    (fun t ht => by rw [pulse t ht,high t]) u (i+j) (by omega) (by omega)
  rw [eq]
  obtain ⟨lo,hi⟩ := Plan.Pinned.fast_pair high n u pos ready
  rcases pair with rfl|rfl
  · rw [show i+↑(2*n-1) = i+2*n-1 by omega,lo]
    simp [show 2*n-1 ≠ 2*n by omega]
  · rwa [decide_eq_true rfl,show i+↑(2*n) = i+2*n by omega]

theorem moving_pin (pulse : ∀ k < h, run x k i = true)
    (u j : Nat) (pos : 0 < n) (pair : j=2*n-1 ∨ j=2*n)
    (ready : 9*n ≤ u) (early : u < h+j) :
    run x u (i+j) = decide (j=2*n) :=
  moving_pin_fast pulse u j pos pair (by omega) early

/-- Agreement expands up to the meeting point of the two light cones.
The histories after the high pulse can be arbitrary, provided they agree. -/
theorem shield_fast (pulse : ∀ k < h, run x k i = true)
    (input : ∀ t, run x t i = run y t i)
    (budget : 7*n+2 ≤ h + n/5) (m j : Nat) (cone : m+j ≤ 4*n) (near : j ≤ m+1) :
    run x (h+m) (i+j) = run y (h+m) (i+j) := by
  have guard (t d : Nat) (hd : 0 < d) (left : t < d) (right : d ≤ t+1) (reach : t+d ≤ 4*n) :
      run x (h+t) (i+d) = run y (h+t) (i+d) := by
    let k := (d+1)/2
    have pos : 0 < k := by unfold k; omega
    have pair : d=2*k-1 ∨ d=2*k := by unfold k; omega
    have ready : 9*k ≤ h+t+k/5 := by unfold k; omega
    have pulse' : ∀ r < h, run y r i = true := fun r hr => (input r).symm.trans (pulse r hr)
    rw [moving_pin_fast pulse _ _ pos pair ready (by omega),
        moving_pin_fast pulse' _ _ pos pair ready (by omega)]
  induction m generalizing j with
  | zero =>
    by_cases z : j=0
    · simpa [z] using input h
    exact guard _ _ (by omega) (by omega) near cone
  | succ m ih =>
    by_cases z : j=0
    · simpa [z] using input (h+(m+1))
    by_cases le : m+1 < j
    · exact guard _ _ (by omega) le near cone
    by_cases hit : j=m+1
    · let k := (j+1)/2
      have pos : 0 < k := by unfold k; omega
      have ready : 9*k ≤ h+m+k/5 := by unfold k; omega
      have mask (w : Row) (high : ∀ t < h, run w t i = true) :
          (run w (h+m) (i+j) || run w (h+m) (i+j+1)) = true := by
        have on := moving_pin_fast high (h+m) (2*k) pos (Or.inr rfl) ready (by unfold k; omega)
        rw [decide_eq_true rfl] at on
        by_cases even : j=2*k
        · rw [even,on];rfl
        rw [show i+↑j+1 = i+↑(2*k) by unfold k at *; omega,on]
        simp
      rw [← Nat.add_assoc,run,run,step,step,localRule,localRule,mask x pulse,
        mask y (fun r hr => (input r).symm.trans (pulse r hr)),
        show i+↑j-1=i+↑(j-1) by omega,ih (j-1) (by omega) (by omega)]
    rw [← Nat.add_assoc,run,run,step,step,
      show i+↑j-1=i+↑(j-1) by omega,show i+↑j+1=i+↑(j+1) by omega,
      ih (j-1) (by omega) (by omega), ih j (by omega) (by omega),
      ih (j+1) (by omega) (by omega)]

theorem shield (pulse : ∀ k < h, run x k i = true)
    (input : ∀ t, run x t i = run y t i)
    (budget : 7*n+2 ≤ h) (m j : Nat) (cone : m+j ≤ 4*n) (near : j ≤ m+1) :
    run x (h+m) (i+j) = run y (h+m) (i+j) :=
  shield_fast pulse input (by omega) m j cone near

theorem Repeats.mult (rep : Repeats x i T p) (t : Nat) (late : T ≤ t) (k : Nat) :
    run x (t+p*k) i = run x t i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,rep _ (by omega),ih]

/-- Tile the periodic tail with copies of a marked block. -/
theorem Repeats.cover {v : Bool} (rep : Repeats x i T p) (hp : 0 < p)
    (late : T ≤ s) (mark : Holds x i s h v) (t : Nat) (ht : s ≤ t) :
    ∃ r, s ≤ r ∧ r ≤ t ∧ t < r+p ∧ Holds x i r h v := by
  let k := (t-s)/p
  have e := Nat.mod_add_div (t-s) p
  have small := Nat.mod_lt (t-s) hp
  refine ⟨s+p*k,by omega,by unfold k; omega,by unfold k; omega,?_⟩
  intro j hj
  rw [show s+p*k+j = s+j+p*k by omega,rep.mult _ (by omega),mark _ hj]

/-- A completely arbitrary intervening word of at most 4*n bits
cannot separate repeated high plateaus of length at least 7*n+2. -/
theorem no_high_plateau_fast (edge : Edge x a) (hp : 0 < p) (rep : Repeats x i T p)
    (late : T ≤ s) (pulse : Holds x i s h true) (budget : 7*n+2 ≤ h + n/5) (len : p ≤ h+4*n) :
    False := by
  apply no_pair (i:=i) (T:=s) edge hp (fun t ht => rep _ (by omega))
  intro t ht
  by_cases same : run x (t+p) (i-1) = run x t (i-1)
  · exact same
  obtain ⟨low,ne⟩ := leak rep (by omega) same
  obtain ⟨r,hr,rt,tr,mark⟩ := rep.cover hp late pulse t ht
  have after : r+h ≤ t := by
    by_cases inside : t-r < h
    · have high := mark (t-r) inside
      rw [Nat.add_sub_of_le rt,low] at high
      contradiction
    omega
  have eq := shield_fast (x:=run x (r+p)) (y:=run x r) (i:=i) (h:=h)
    (fun k hk => by rw [← run_add,show r+p+k=r+k+p by omega,rep _ (by omega),mark _ hk])
    (fun u => by rw [← run_add,← run_add,show r+p+u=r+u+p by omega,rep _ (by omega)])
    budget (t-(r+h)) 1 (by omega) (by omega)
  rw [← run_add,← run_add,show r+p+(h+(t-(r+h)))=t+p by omega,
    show r+(h+(t-(r+h)))=t by omega,Int.natCast_one] at eq
  exact False.elim (ne eq)

theorem center_high_plateau_fast (hp : 0 < p) (rep : Repeats Counter.one 0 T p)
    (late : T ≤ s) (pulse : Holds Counter.one 0 s h true)
    (budget : 7*n+2 ≤ h + n/5) (len : p ≤ h+4*n) : False :=
  no_high_plateau_fast single hp rep late pulse budget len

theorem no_high_plateau (edge : Edge x a) (hp : 0 < p) (rep : Repeats x i T p)
    (late : T ≤ s) (pulse : Holds x i s h true) (budget : 7*n+2 ≤ h) (len : p ≤ h+4*n) :
    False :=
  no_high_plateau_fast edge hp rep late pulse (n:=n) (by omega) len

theorem center_high_plateau (hp : 0 < p) (rep : Repeats Counter.one 0 T p)
    (late : T ≤ s) (pulse : Holds Counter.one 0 s h true)
    (budget : 7*n+2 ≤ h) (len : p ≤ h+4*n) : False :=
  no_high_plateau single hp rep late pulse budget len

end Rule30.Center
