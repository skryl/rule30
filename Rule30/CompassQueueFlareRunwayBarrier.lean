import Rule30.QuickLibrarySteerBarrierGuard
import Rule30.WatchHeadCanalEastFlight

/-! Arbitrarily many contacts with late moving heads cannot reach
a fixed detector through the permanent eastbound steering front.
The contacts need no bound on their response times. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Barrier
open Quick.Seven.Library.Steer (Present base wall)
open Quick.Seven.Library.Steer.Barrier (guard boundary limit protectedSide)
open Tower.Sentry.Canal.East (Tail position Far Responds)
open Pulse (Word)
open Fast (Clock)

variable {x : Row} {a r : Int} {c : Clock} {u j t : Nat} {v : Word}

theorem tail (h : Present x a true) : Tail x a 137 := by
  refine ⟨by decide,?_⟩
  intro i l
  rw [h.below _ (by omega),h.below _ l]
  unfold wall base
  congr 2
  omega

/-- Two sufficient inequalities, for the steering register and
the residual ordinary light cone, respectively. -/
def Late (c : Clock) (a r : Int) (n : Nat) :=
  9900+44*↑(c.P*c.E:Nat)≤6*(↑n:Int) ∧
  5*(r+↑(Quick.Seven.Library.Steer.Barrier.limit a r)-a+137)+4*↑(c.P*c.E:Nat)≤6*(↑n:Int)

def LateOne (c : Clock) (a r : Int) (n : Nat) :=
  13860+44*↑(c.P*c.E:Nat)≤26*(↑n:Int) ∧
  7*(r+↑(Quick.Seven.Library.Steer.Barrier.limit a r)-a+137)+4*↑(c.P*c.E:Nat)≤10*(↑n:Int)

theorem above (h : Present c.x a true)
    (e : c.E+u=launch j v) (z : v≠[]) (p : c.P*u=t+1) (l : Late c a r (t+1)) :
    guard a r t≤position c j u := by
  have q := (tail h).speed e z
  unfold Late at l
  unfold Quick.Seven.Library.Steer.Barrier.guard boundary
  omega

theorem aboveOne (h : Present c.x a true)
    (e : c.E+u=launch j v) (z : v.head?=some true) (p : c.P*u=t+1)
    (l : LateOne c a r (t+1)) : guard a r t≤position c j u := by
  have q := (tail h).one e z
  unfold LateOne at l
  unfold Quick.Seven.Library.Steer.Barrier.guard boundary
  omega

def contact (c : Clock) (a r : Int) (t : Nat) (i : Int) :=
  ∃ j u v, c.E+u=launch j v ∧ c.P*u=t+1 ∧ position c j u≤i ∧
    ((v≠[] ∧ Late c a r (t+1)) ∨ (v.head?=some true ∧ LateOne c a r (t+1)))

theorem allContacts (h : Present c.x a true) {z : Nat → Row}
    (s : z 0=c.x)
    (g : ∀ t i,z (t+1) i≠Rule30.step (z t) i → contact c a r t i) :
    ∀ n,∀ i≤r,z n i=run c.x n i := by
  have l : ∀ t i,i<guard a r t → z (t+1) i=Rule30.step (z t) i := by
    intro t i a
    apply Classical.byContradiction
    intro e
    obtain ⟨j,u,v,f,p,k,d⟩ := g t i e
    rcases d with ⟨w,b⟩|⟨w,b⟩
    · have m := above h f w p b
      omega
    have m := aboveOne h f w p b
    omega
  rw [←s] at h ⊢
  exact protectedSide h l

def change (x y : Row) (n t : Nat) :=
  if t<n then run x t else run y (t-n)

theorem blocked (h : Present c.x a true) (e : c.E+u=launch j v)
    (l : (v≠[] ∧ Late c a r (c.P*u)) ∨ (v.head?=some true ∧ LateOne c a r (c.P*u)))
    {y : Row} (g : Far (run c.x (c.P*u)) y (position c j u)) :
    ∀ n,∀ i≤r,run y n i=run c.x (c.P*u+n) i := by
  have p : 0<c.P*u := by unfold Late LateOne at l;omega
  have q : ∀ t i,change c.x y (c.P*u) (t+1) i≠Rule30.step (change c.x y (c.P*u) t) i →
      contact c a r t i := by
    intro t i d
    rw [change,change] at d
    rcases Nat.lt_trichotomy (t+1) (c.P*u) with f|f|f
    · rw [if_pos f,if_pos (by omega),run] at d
      contradiction
    · rw [if_neg (by omega),if_pos (by omega),show t+1-c.P*u=0 by omega,run] at d
      refine ⟨j,u,v,e,f.symm,?_,by rw [f];exact l⟩
      apply Int.le_of_not_gt
      intro w
      have b := g i w
      rw [←f,run] at b
      exact d b.symm
    rw [if_neg (by omega),if_neg (by omega),show t+1-c.P*u=t-c.P*u+1 by omega,run] at d
    contradiction
  have s : change c.x y (c.P*u) 0=c.x := by rw [change,if_pos p,run]
  intro n i d
  have b := allContacts h s q (c.P*u+n) i d
  rwa [change,if_neg (by omega),Nat.add_sub_cancel_left] at b

theorem forever (h : Present c.x a true) (e : c.E+u=launch j v)
    (l : (v≠[] ∧ Late c a r (c.P*u)) ∨ (v.head?=some true ∧ LateOne c a r (c.P*u)))
    (d : Nat) : ¬Responds (run c.x (c.P*u)) (position c j u) r d := by
  rintro ⟨y,g,t,_,i,k,f⟩
  rw [←run_add] at f
  exact f (blocked h e l g t i k).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Barrier
