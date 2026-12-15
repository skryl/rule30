import Rule30.CompassGrowthCounterWalkerRead

/-!
One cursor and one direction bit. Start facing out at zero. At the
origin facing back, observe an instruction and begin an excursion.
Turn at the midpoint, waiting a single tick for odd durations. No
timer or target distance persists between ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker

inductive Mark where
  | out (site : Nat)
  | back (site : Nat)
  deriving DecidableEq, Repr

def Mark.site : Mark → Nat
  | .out j | .back j => j

def choose (j n : Nat) : Mark :=
  if 2*j+2≤n then .out (j+1)
  else if 2*j+1=n then .back j else .back (j-1)

/-- Only the outbound test needs inversion. On return to zero the
incoming row gives the next instruction result directly. -/
def advance (s : Crop) : Mark → Mark
  | .out 0 => .back 0
  | .out (j+1) => choose (j+1) (1+jump (past s (j+1)))
  | .back 0 => choose 0 (1+jump (align s))
  | .back (j+1) => .back j

def track (s : Nat → Crop) : Nat → Mark
  | 0 => .out 0
  | t+1 => advance (s t) (track s t)

def fire (s : Crop) (a : Mark) := decide (a=.back 0) && alarm (align s)

theorem slow (s : Crop) (a : Mark) :
    let i := a.site
    let j := (advance s a).site
    i≤j+1 ∧ j≤i+1 := by
  have e (i n : Nat) : i≤(choose i n).site+1 ∧ (choose i n).site≤i+1 := by
    rw [choose]
    split
    · simp only [Mark.site];omega
    split <;> simp only [Mark.site] <;> omega
  cases a with
  | out i =>
    cases i with
    | zero => simp [advance,Mark.site]
    | succ i => exact e (i+1) _
  | back i =>
    cases i with
    | zero => exact e 0 _
    | succ i => simp [advance,Mark.site];omega

theorem near (s : Nat → Crop) (t : Nat) : (track s t).site≤t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [track]
    exact Nat.le_trans (slow _ _).2 (Nat.succ_le_succ ih)

def position (n j : Nat) : Mark :=
  if j=0 then .back 0 else if 2*j≤n then .out j else .back (n-j)

theorem start (n : Nat) : position n 0=.back 0 := by simp [position]

theorem finish (n : Nat) : position n n=.back 0 := by
  unfold position
  split
  · rfl
  rw [if_neg (by omega),Nat.sub_self]

theorem active {n j : Nat} (l : j<n) : position n j=.back 0 ↔ j=0 := by
  unfold position
  split
  · simp_all
  split <;> simp_all <;> omega

theorem outward {n j : Nat} (h : 2*j≤n) :
    choose j n=position n (j+1) := by
  rw [position,if_neg (by omega),choose]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (show ¬2*(j+1)≤n by omega)]
  split <;> congr 1 <;> omega

variable {s : Nat → Crop}

theorem motion (a : Clear s) {t : Nat} (q : remaining s 1 t=0) (j : Nat)
    (l : j<1+jump (align (s t))) :
    let n := 1+jump (align (s t))
    advance (s (t+j)) (position n j)=position n (j+1) := by
  let n := 1+jump (align (s t))
  change advance _ (position n j)=position n (j+1)
  by_cases b : j=0
  · subst j
    rw [start,advance,Nat.add_zero]
    exact outward (by omega)
  by_cases h : 2*j≤n
  · rw [position,if_neg b,if_pos h]
    cases j with
    | zero => contradiction
    | succ j =>
      rw [advance,a t q _ h]
      exact outward h
  change j<n at l
  rw [position,if_neg b,if_neg h,show n-j=(n-(j+1))+1 by omega,advance,
    position,if_neg (by omega),if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker
