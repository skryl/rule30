import Rule30.CompassGrowthCounterRatesRelease

/-!
The three positions can be routed at speed at most one, exchanging
roles at a handoff. At a zero the unused position returns by 143
sites per 143 ticks until the same discrepancy is encountered.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon

def near (t : Nat) (i j : Int) := i-j≤↑t ∧ j-i≤↑t

def travels (u v : Cursor) (t : Nat) :=
  (near t u.active v.active ∧ near t u.slow v.slow ∧ near t u.quick v.quick) ∨
  (near t u.slow v.active ∧ near t u.active v.slow ∧ near t u.quick v.quick) ∨
  (near t u.quick v.active ∧ near t u.slow v.slow ∧ near t u.active v.quick)

def reset (s : Task) := (if s.fast then 4 else 2)*s.receiver

variable (n : Nat) (s : Task)

theorem idle : (cursor n s).choose s.fast=probe n (reset s) := by
  cases f : s.fast <;> simp [cursor,Cursor.choose,reset,f]

theorem delay (a : s.remaining=0) : lag n s=143*reset s+hop (!s.fast) := by
  rw [lag,if_pos a,Cursor.settle,Bool.not_not,idle]
  unfold probe;omega

theorem speed : travels (cursor n s) (cursor n s.onward) (lag n s) := by
  rw [Task.onward]
  split
  · rename_i e
    rw [←turned,delay n s e]
    cases f : s.fast
    · right;right
      simp only [cursor,Cursor.turn,Cursor.choose,reset,f,probe,near,e]
      simp
      all_goals omega
    right;left
    simp only [cursor,Cursor.turn,Cursor.choose,reset,f,probe,near,e]
    simp
    all_goals omega
  rename_i e
  rw [←advanced n s e,lag,if_neg e]
  left
  rw [Cursor.march]
  split <;> simp [near] <;> omega

theorem VisitAt.resetScan {n : Nat} {s : Task} {y : Row} (u : VisitAt n s y)
    {j : Nat} (a : j≤reset s) :
    test (run y (143*j)) s.fast ((cursor n s).choose s.fast+143*↑j)=decide (j=reset s) := by
  obtain ⟨z,t,h,f,rfl⟩ := u
  have g : (t+143*j)%11=phase s.fast := by omega
  rw [←run_add,idle,show probe n (reset s)+143*↑j=probe n (reset s-j) by unfold probe;omega,
    (h.scan g _).2.1]
  exact decide_eq_decide.mpr (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
