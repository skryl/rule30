import Rule30.ForwardLoomGridDial

/-! At outer radius k, first process the lower triangle from
left to right, then the upper triangle from bottom to top.
This orders all off-diagonal control bits strictly. -/
namespace Rule30.ForwardLoom.Grid
open Grid.Dial (Sample series seriesAt seriesClear ofSeries before bit)

def trial (n i j : Nat) : Sample := ⟨rank n i,order n i j,date n i j,false⟩
def column (n k i : Nat) := trial n (k-1-i) k
def band (n k : Nat) := series (trial n k) k++series (column n k) k
def trials (n : Nat) : Nat → List Sample
  | 0 => []
  | k+1 => band n (k+1)++trials n k

variable (n : Nat) {i j k : Nat}

theorem validTrial (h : i≤n) (l : j≤n) (a : j≠i) : Dial.valid (trial n i j) := by
  have s := small n h l
  exact ⟨show order n i j+4≤rank n i by unfold rank Spark.rank;omega,physical n h l a⟩

theorem validBand (h : k≤n) : Dial.clear (band n k) := by
  unfold band
  apply Dial.join
  · apply seriesClear
    · exact fun i l => validTrial n h (by omega) (by omega)
    intro i j u v
    have := lower n h v
    have := lower n h (show i<k by omega)
    have := jump u
    have := pos i
    show loss n k j<loss n k i
    omega
  · apply seriesClear
    · intro i l
      apply validTrial n _ h <;> omega
    intro i j u v
    have := upper n h (show k-1-j<k by omega)
    have := upper n h (show k-1-i<k by omega)
    have := jump (show k-1-j<k-1-i by omega)
    have := pos (k-1-j)
    show loss n (k-1-j) k<loss n (k-1-i) k
    omega
  intro a u b v
  obtain ⟨i,l,rfl⟩ := ofSeries u
  obtain ⟨j,m,rfl⟩ := ofSeries v
  have := upper n h (show k-1-j<k by omega)
  have := lower n h l
  have := jump l;have := jump (show k-1-j<k by omega);have := pos k
  show loss n (k-1-j) k<loss n k i
  omega

theorem rangeBand (h : k≤n) {a : Sample} (l : a∈band n k) :
    1248*scale n+12*scale k≤bit a+39 ∧ bit a+39≤1248*scale n+60*scale k := by
  rcases List.mem_append.mp l with u|u
  · obtain ⟨i,g,rfl⟩ := ofSeries u
    have := lower n h g;have := jump g
    change _≤loss n k i+39 ∧ loss n k i+39≤_
    omega
  obtain ⟨i,g,rfl⟩ := ofSeries u
  have := upper n h (show k-1-i<k by omega)
  have := jump (show k-1-i<k by omega)
  change _≤loss n (k-1-i) k+39 ∧ loss n (k-1-i) k+39≤_
  omega

theorem member {a : Sample} (e : a∈trials n k) : ∃r,r≤k ∧ a∈band n r := by
  induction k with
  | zero => simp [trials] at e
  | succ k ih =>
    rw [trials,List.mem_append] at e
    rcases e with u|u
    · exact ⟨k+1,by omega,u⟩
    obtain ⟨r,h,g⟩ := ih u
    exact ⟨r,by omega,g⟩

theorem contains (h : i≤k) (l : j≤k) (b : j≠i) : trial n i j∈trials n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [trials,List.mem_append]
    by_cases u : i=k+1
    · subst i;exact .inl (List.mem_append_left _ (seriesAt _ (by omega : j<k+1)))
    by_cases v : j=k+1
    · subst j
      have g := seriesAt (column n (k+1)) (by omega : k-i<k+1)
      rw [column,show k+1-1-(k-i)=i by omega] at g
      exact .inl (List.mem_append_right _ g)
    exact .inr (ih (by omega) (by omega))

theorem clear (h : k≤n) : Dial.clear (trials n k) := by
  induction k with
  | zero => simp [trials,Dial.clear]
  | succ k ih =>
    rw [trials]
    apply Dial.join (validBand n h) (ih (by omega))
    intro a u b v
    obtain ⟨r,l,e⟩ := member n v
    have := jump (show r<k+1 by omega)
    have := pos r
    have := rangeBand n h u
    have := rangeBand n (by omega : r≤n) e
    unfold before;omega

end Rule30.ForwardLoom.Grid
