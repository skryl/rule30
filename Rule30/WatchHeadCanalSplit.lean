import Rule30.WatchHeadCanalCompareUnique
import Rule30.WatchHeadCanalCompareCode
import Rule30.CompassBellCrestSplitEncoding

/-!
The structured 36-phase table on an intact period-533 medium.
One defect per count. The height controls their common displacement
so each command has room for a positive number of ordinary ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Split
open Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split

def reserve (h : Nat) := Input.fuel h/129+1

def offset : Nat → Nat
  | 0 => reserve 0
  | h+1 => max (reserve (h+1)) (offset h+2^h+1)

theorem enough (h : Nat) : Input.fuel h<129*offset h := by
  have v : reserve h≤offset h := by
    cases h with
    | zero => exact Nat.le_refl _
    | succ h => rw [offset];omega
  unfold reserve at v
  omega

theorem ordered {h k : Nat} (e : h<k) : offset h+2^h<offset k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [offset]
    apply Nat.lt_of_lt_of_le _ (Nat.le_max_right _ _)
    rcases Nat.lt_or_eq_of_le (show h≤k by omega) with l|rfl
    · exact Nat.lt_trans (ih l) (Nat.lt_succ_of_le (Nat.le_add_right _ _))
    omega


def first (a : Input) := offset a.h+a.n
def second (a : Input) := offset a.h+a.m
def layout (a : Input) := Compare.board .gt (first a) (second a)
def report (a : Input) := 206+1677*second a

def code := panel .gt (fun w => offset (height w)+rightCount w)
  (fun w => offset (height w)+leftCount w)

theorem position (a : Input) : code.row a.seed=layout a := by
  rw [code,Compare.installed,heightCorrect,rightCorrect,leftCorrect]
  rfl

theorem identity {a b : Input} (e : first a=first b) (g : second a=second b) : a=b := by
  have q := a.right
  have p := b.right
  unfold first at e
  unfold second at g
  have u : a.h=b.h := by
    by_cases l : a.h<b.h
    · have := ordered l;omega
    by_cases k : b.h<a.h
    · have := ordered k;omega
    omega
  cases a
  cases b
  congr <;> simp_all <;> omega

theorem yes {a : Input} (p : a.hit) : Watched.Control.First (layout a) (report a) := by
  apply positive
  exact Nat.add_lt_add_left p _

theorem verdict (a : Input) : Watched.alarm.eventually (layout a) ↔ a.hit := by
  rw [layout,reports,result,decide_eq_true_eq]
  unfold first second Input.hit
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Split
