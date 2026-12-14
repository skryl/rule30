import Rule30.NorBank

/-!
A growing sequence of command addresses on the one-site orbit.
At each new address the ordinary run writes two NOR results three
ticks apart. In a diagnostic run each of these results may be
flipped independently. The next writer still receives precisely
the same setup, including after an infinite schedule of tests.
-/
namespace Rule30.NorStream
open Counter Pulse NorSweep BlockReturn Writeback

/-- Epoch i begins at this tick. Use right-moving coordinates. -/
def epoch (i : Nat) := 49 + 16*i

/-- The command address first encountered in epoch i. -/
def site (i : Nat) : Int := -84 - 32*(i:Int)

theorem site_neg (i : Nat) : site i < 0 := by unfold site;omega

theorem site_order {i k : Nat} (h : i < k) : site k < site i - 1 := by
  unfold site
  omega

theorem epoch_add (i : Nat) : epoch (i+1) = epoch i+16 := by unfold epoch;omega

/-- A diagnostic choice flips exactly the indicated output cell. -/
def toggle (x : Row) (j : Int) (e : Bool) : Row :=
  fun i => if i=j then x i ^^ e else x i

@[simp] theorem unchanged (x : Row) (j : Int) : toggle x j false = x := by
  funext i
  simp [toggle]

def test (a b : Bool) (k : Nat) :=
  if k = 7 then a else if k = 10 then b else false

abbrev Choices := Nat → Bool
def off : Choices := fun _ => false

def head (t : Nat) := (t-49)/16
def event (a b : Choices) (t : Nat) :=
  test (a (head t)) (b (head t)) ((t-49)%16)

/-- With all choices off this is ordinary evolution. The two
choice sequences only serve to quantify causal dependence. -/
def trace (a b : Choices) : Nat → Row
  | 0 => one
  | t+1 => toggle (cell (trace a b t) 1) (site (head (t+1))) (event a b (t+1))

theorem ordinary (t : Nat) : trace off off t = cell one t := by
  induction t with
  | zero => funext i;rw [trace,Pulse.start]
  | succ t ih =>
    rw [trace,show event off off (t+1) = false by simp [event,test,off],unchanged,ih,← step_rows]

theorem initial (a b : Choices) (t : Nat) (ht : t ≤ 49) : trace a b t = cell one t := by
  induction t with
  | zero => funext i;rw [trace,Pulse.start]
  | succ t ih =>
    rw [trace,show event a b (t+1) = false by simp [event,test,show t+1-49=0 by omega],
      unchanged,ih (by omega),← step_rows]

theorem local_step (a b : Choices) (i k : Nat) (hk : k < 16) :
    trace a b (epoch i+k+1) =
      toggle (cell (trace a b (epoch i+k)) 1) (site i) (test (a i) (b i) (k+1)) := by
  by_cases last : k=15
  · rw [trace,show event a b (epoch i+k+1) = false by
      rw [event,show (epoch i+k+1-49)%16=0 by unfold epoch;omega];rfl,unchanged,
      show test (a i) (b i) (k+1)=false by simp [test,last],unchanged]
  rw [trace,event,show head (epoch i+k+1) = i by unfold head epoch;omega,
    show (epoch i+k+1-49)%16 = k+1 by unfold epoch;omega]

theorem blank (a b : Choices) (t : Nat) : Blank (trace a b t) (0:Nat) := by
  induction t with
  | zero =>
    intro i hi
    exact decide_eq_false (by omega)
  | succ t ih =>
    intro i hi
    have := site_neg (head (t+1))
    rw [trace,toggle,if_neg (by omega),front ih _ _ hi]

/-- As of the beginning of epoch i, all later interventions are
confined to address i and lower addresses. -/
theorem right (a b : Choices) (i t r : Nat) (ht : epoch i ≤ t) :
    Above (site i+1) (trace a b (t+r)) (cell (trace a b t) r) := by
  induction r with
  | zero => intro j _;simp
  | succ r ih =>
    intro j hj
    have bound : site (head (t+r+1)) < j := by
      unfold site head at *
      unfold epoch at ht
      omega
    rw [← Nat.add_assoc,trace,toggle,if_neg (by omega),step_rows]
    exact ih.after 1 _ hj

/-- Once the second output is written, even the reader's marker
is protected from every subsequent intervention. -/
theorem untouched (a b : Choices) (i r : Nat) :
    Above (site i-1) (trace a b (epoch i+10+r)) (cell (trace a b (epoch i+10)) r) := by
  induction r with
  | zero => intro j _;simp
  | succ r ih =>
    intro j hj
    rw [← Nat.add_assoc,trace,step_rows]
    have next := ih.after 1 _ hj
    by_cases later : i < head (epoch i+10+r+1)
    · have := site_order later
      rwa [toggle,if_neg (by omega)]
    have done : event a b (epoch i+10+r+1) = false := by
      unfold event test
      unfold head epoch at *
      split
      · omega
      split
      · omega
      rfl
    rwa [done,unchanged]

end Rule30.NorStream
