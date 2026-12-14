import Rule30.NorDestination

/-!
The handed-off selector and both of its targets coexist at a
growing number of addresses. All previous choices coexist, even
with arbitrary changes at every later stage's permitted sites.
-/
namespace Rule30.NorHandoff
open Counter Pulse Writeback BlockReturn
open NorSweep (Gate)

variable {i k n : Nat}

/-- From one second-selector tick to the next, later choices
cannot reach any of the present command or reader addresses. -/
theorem local_return (p : Tests) (i : Nat) :
    Above (addr i-1) (state p (i+1)) (cell (state p i) 80) := by
  have low : addr (i+1)+34 < addr i-1 := by unfold addr;omega
  have hi : Above (addr i-1) (source p (i+1)) (cell (state p i) 64) := by
    intro j hj
    rw [source,first,prior,NorStream.toggle,if_neg (by omega),← step_rows]
    rfl
  intro j hj
  have h := hi.after 16 j hj
  rw [← step_rows] at h
  rw [state,second,NorStream.toggle,if_neg (by omega),NorStream.toggle,
    if_neg (by omega),NorStream.toggle,if_neg (by omega)]
  exact h

theorem compatible (p : Tests) (h : i ≤ k) :
    Above (addr i-1) (state p k) (cell (state p i) (80*(k-i))) := by
  induction k with
  | zero =>
    rw [show i=0 by omega]
    intro j _;simp
  | succ k ih =>
    by_cases eq : i=k+1
    · rw [eq]
      intro j _;simp
    intro j hj
    rw [local_return _ _ _ (by unfold addr at *;omega),
      show 80*(k+1-i)=80*(k-i)+80 by omega,step_rows]
    exact (ih (by omega)).after _ _ hj

private theorem blank_first (p : Tests) (i : Nat) :
    Blank (prior p i) (0:Nat) → Blank (source p i) (0:Nat) := by
  intro h j hj
  rw [source,first,NorStream.toggle,if_neg (by unfold addr;omega),front h _ _ hj]

private theorem blank_second (p : Tests) (i : Nat)
    (h : Blank (source p i) (0:Nat)) : Blank (state p i) (0:Nat) := by
  intro j hj
  rw [state,second,NorStream.toggle,if_neg (by unfold addr;omega),NorStream.toggle,
    if_neg (by unfold addr;omega),NorStream.toggle,if_neg (by unfold addr;omega),
    front h _ _ hj]

theorem blank (p : Tests) (i : Nat) : Blank (state p i) (0:Nat) := by
  induction i with
  | zero =>
    apply blank_second _ _ (blank_first _ _ _)
    intro j hj
    rw [prior,front (show Blank one (0:Nat) from fun _ h => decide_eq_false (by omega)) _ _ hj]
  | succ i ih =>
    intro j hj
    rw [local_return _ _ _ (by unfold addr;omega),front ih _ _ hj]

def period (i : Nat) := delay 0 (1047+160*i)

def pick : Nat → Nat
  | 0 => 0
  | i+1 => pick i + period (pick i)

theorem pick_lt (h : i < n) : pick i < pick n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pos : 0 < period (pick n) := Nat.two_pow_pos _
    rw [pick]
    by_cases eq : i=n
    · rw [eq];omega
    have := ih (by omega)
    omega

theorem pick_mono (h : i ≤ n) : pick i ≤ pick n := by
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · rw [eq];omega
  exact Nat.le_of_lt (pick_lt lt)

theorem aligned (h : i ≤ n) : period (pick i) ∣ 80*(pick n-pick i) := by
  induction n with
  | zero =>
    rw [show i=0 by omega];simp
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq];simp
    have le : i ≤ n := by omega
    have mon := pick_mono le
    have d : period (pick i) ∣ period (pick n) :=
      Nat.pow_dvd_pow 2 (by omega : 0+(1047+160*pick i) ≤ 0+(1047+160*pick n))
    rw [show pick (n+1)-pick i=(pick n-pick i)+period (pick n) by
      rw [show pick (n+1)=pick n+period (pick n) by rfl];omega,Nat.mul_add]
    exact Nat.dvd_add (ih le) (Nat.dvd_mul_left_of_dvd d _)

/-- The whole right-moving suffix, including the second selector,
the two raw commands and their reader markers, returns together. -/
theorem returned (p : Tests) (h : i ≤ n) :
    Above (addr (pick i)-1) (state p (pick n)) (state p (pick i)) := by
  have own (r : Nat) : Above (addr (pick i)-1)
      (cell (state p (pick i)) (period (pick i)*r)) (state p (pick i)) := by
    intro j hj
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,period,periodic (blank _ _) _ _ _ (by unfold addr at hj;omega)]
      exact ih
  obtain ⟨r,eq⟩ := aligned h
  have g := compatible p (pick_mono h)
  rw [eq] at g
  exact fun j hj => (g _ hj).trans (own r _ hj)

/-- At every later common visit, both commands are physically
consumed in NOR gates. Their outputs report the selected destination
when both incoming data bits are high. -/
theorem simultaneous (p : Tests) (h : i ≤ n) :
    let j := addr (pick i)
    let x := state p (pick n)
    let a := (p (pick i)).data
    Gate (cell x 16) (j+4) a.high false ∧
    cell x 17 (j+3) = !a.high ∧
    Gate (cell x 18) j a.low false ∧
    cell x 19 (j-1) = !a.low := by
  intro j x a
  have eq : Above (j-1) x (state p (pick i)) := returned p h
  obtain ⟨hi,lo⟩ := routed p (pick i)
  have g := hi.agree (x:=cell x 16) (fun s hs => eq.after _ s (by unfold j;omega))
  have f := lo.agree (eq.after 18)
  refine ⟨g,?_,f,?_⟩
  · rw [show (17:Nat)=16+1 by decide,step_rows,
      show j+3=j+4-1 by omega,g.result]
    simp [NorSweep.nor,a]
  rw [show (19:Nat)=18+1 by decide,step_rows,f.result]
  simp [NorSweep.nor,a]

theorem growing (h : i ≤ n) :
    let j := addr (pick i)
    let t := link (pick n)
    Gate (cell one (t+16)) (j+4) true false ∧
    cell one (t+17) (j+3) = false ∧
    Gate (cell one (t+18)) j false false ∧
    cell one (t+19) (j-1) = true := by
  have g := simultaneous natural h
  dsimp only at g
  simp only [actual,← step_rows] at g
  exact g

end Rule30.NorHandoff
