import Rule30.MovingLinkCourse
import Rule30.WatchHeadCanalDiagonalPlate

/-! Consequences of a finite discrepancy test at slope 41/53.
All consequences in this file take the local test as an explicit
hypothesis. -/
namespace Rule30.MovingLink.Angle
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Frontier.Diagonal (bit fieldAt same)

def Wrong (x : Row) (a : Int) (t : Nat) (i : Int) :=
  run x t i ≠ bit (a+i-41*↑t)

def rank (t : Nat) (i : Int) : Int := 53*i-41*↑t

/-- A local comparison of the next discrepancy with the current one. -/
def Drop : Prop :=
  ∀ (x : Row) (a : Int) (t : Nat) (i : Int), 263≤t → Wrong x a t i →
    ∃ (u : Nat) (j : Int), t≤u+263 ∧ u≤t+128 ∧ Wrong x a u j ∧ rank u j<rank t i

variable {x : Row} {a d i : Int} {t n p : Nat}

theorem descend (D : Drop) (e : Wrong x a t i) (h : 263*n≤t) :
    ∃ (u : Nat) (j : Int), t≤u+263*n ∧ u≤t+128*n ∧
      Wrong x a u j ∧ rank u j+↑n≤rank t i := by
  induction n generalizing t i with
  | zero => exact ⟨t,i,by omega,by omega,e,by omega⟩
  | succ n ih =>
    obtain ⟨v,k,l,r,w,q⟩ := D x a t i (by omega) e
    obtain ⟨u,j,f,g,b,c⟩ := ih w (by omega)
    exact ⟨u,j,by omega,by omega,b,by omega⟩

/-- With the rank bounded below, every late discrepancy must be
strictly farther east than the original line, by a growing amount. -/
theorem escapes (D : Drop) (k : Int)
    (l : ∀ u j, Wrong x a u j → k≤rank u j) (e : Wrong x a t i) :
    k+↑(t/263:Nat)≤rank t i := by
  obtain ⟨u,j,_,_,w,q⟩ := descend (n:=t/263) D e (by omega)
  have := l u j w
  omega

def origin (d : Int) := -d-41*11

theorem lowerBound {j s u : Nat} (q : s%13=j%13)
    (l : Lower (run x (s+u)) (d+41*↑j) (11+u))
    (e : Wrong x (origin d) (s+u) i) : d+41*↑j<i := by
  apply Classical.byContradiction
  intro g
  let k := (d+41*↑j-i).toNat
  have r : i=d+41*↑j-↑k := by omega
  apply e
  rw [r,l,←fieldAt]
  apply same
  unfold origin
  omega

theorem upperWitness {j s : Nat} (q : s%13=j%13)
    (v : ¬Lower (run x s) (d+41*↑j+41) 10) :
    ∃ i, i≤d+41*↑j+41 ∧ Wrong x (origin d) s i := by
  apply Classical.byContradiction
  intro h
  apply v
  intro k
  let i := d+41*↑j+41-↑k
  have g : run x s i=bit (origin d+i-41*↑s) :=
    Classical.byContradiction fun r => h ⟨i,by unfold i;omega,r⟩
  rw [show d+41*↑j+41-↑k=i from rfl,g,←fieldAt]
  apply same
  unfold origin i
  omega

end Rule30.MovingLink.Angle
