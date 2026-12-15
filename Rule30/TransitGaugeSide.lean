import Rule30.Front
import Rule30.Simulation

/-!
Two independently supplied counts. The negative sites encode m,
the positive sites encode n, and site zero starts low. Both counts
decrease on each tick. On the first asynchronous arrival the
next bit at site zero goes high.
-/
namespace Rule30.Transit.Gauge

def west (m : Nat) (j : Int) :=
  decide (j= -1-↑m ∨ (j< -1-↑m ∧ j%2=1))

def West (x : Row) (m : Nat) := ∀ j≤0, x j=west m j

def East (x : Row) (n : Nat) :=
  ∀ j : Int, 0<j → j≤1+↑n → x j=decide (j=1+↑n)

structure Holds (x : Row) (m n : Nat) : Prop where
  left : West x m
  right : East x n

def seed (m n : Nat) (z : Row) : Row := fun j =>
  if j≤0 then west m j else if j≤1+↑n then decide (j=1+↑n) else z j

variable {x : Row} {m n : Nat}

theorem installed (m n : Nat) (z : Row) : Holds (seed m n z) m n where
  left j hj := by rw [seed,if_pos hj]
  right j hj h := by rw [seed,if_neg (by omega),if_pos h]

theorem West.center (h : West x m) : x 0=false := by
  rw [h 0 (by decide),west,decide_eq_false (by omega)]

theorem West.neighbor (h : West x m) : x (-1)=decide (m=0) := by
  rw [h _ (by decide),west]
  apply decide_eq_decide.mpr
  omega

theorem East.neighbor (h : East x n) : x 1=decide (n=0) := by
  rw [h 1 (by decide) (by omega)]
  apply decide_eq_decide.mpr
  omega

private theorem decrease (m : Nat) (j : Int) (hj : j<0) :
    localRule (west m (j-1)) (west m j) (west m (j+1))=west (m-1) j := by
  apply Bool.eq_iff_iff.mpr
  have xor : ∀ a b : Bool, (a ^^ b)=true ↔ ¬(a=true ↔ b=true) := by decide
  simp only [localRule,west,xor,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem Holds.left_step (h : Holds x m n) (j : Int) (hj : j<0) :
    step x j=west (m-1) j := by
  rw [step,h.left _ (by omega),h.left _ (by omega),h.left _ (by omega)]
  exact decrease _ _ hj

theorem Holds.right_step (h : Holds x m n) : East (step x) (n-1) := by
  intro j hj hu
  have lo : x (j-1)=false := by
    by_cases e : j-1=0
    · rw [e,h.left.center]
    rw [h.right _ (by omega) (by omega),decide_eq_false (by omega)]
  rw [step,lo,localRule,Bool.false_xor]
  by_cases z : n=0
  · rw [h.right _ hj (by omega),decide_eq_true (by omega),Bool.true_or,
      decide_eq_true (by omega)]
  rw [h.right _ hj (by omega),h.right _ (by omega) (by omega),
    decide_eq_false (by omega),Bool.false_or]
  apply decide_eq_decide.mpr
  omega

theorem Holds.output (h : Holds x m n) :
    step x 0=(decide (m=0) ^^ decide (n=0)) := by
  rw [step,show (0:Int)-1= -1 by decide,show (0:Int)+1=1 by decide,
    h.left.neighbor,h.left.center,h.right.neighbor,localRule,Bool.false_or]

theorem Holds.next (h : Holds x m n) (ok : m=0 ↔ n=0) :
    Holds (step x) (m-1) (n-1) := by
  refine ⟨?_,h.right_step⟩
  intro j hj
  by_cases z : j=0
  · have low : west (m-1) 0=false := by rw [west,decide_eq_false (by omega)]
    have e : decide (m=0)=decide (n=0) := decide_eq_decide.mpr ok
    rw [z,h.output,e,low]
    simp
  exact h.left_step _ (by omega)

theorem Holds.before (h : Holds x m n) (t : Nat) (hm : t≤m) (hn : t≤n) :
    Holds (run x t) (m-t) (n-t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run,← Nat.sub_sub,← Nat.sub_sub]
    exact (ih (by omega) (by omega)).next (by omega)

theorem Holds.equal (h : Holds x n n) (t : Nat) :
    Holds (run x t) (n-t) (n-t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run,← Nat.sub_sub]
    exact ih.next Iff.rfl

end Rule30.Transit.Gauge
