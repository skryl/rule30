import Rule30.TrackFlagWalkMotion
import Rule30.TrackFlagWalkCone

/-! A clockless test reading only offsets 0, 1, 2. An observed
stop means the views are incompatible with motion at speed one.
The test can miss a stop if both movements fit the same views. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def view (p : CTS.Program) (x : Row) (t : Nat) : Row := fun i => run x t (path p t+i)

def seen (p : CTS.Program) (x : Row) (t : Nat) :=
  if t=0 then false else
  let a := view p x (t-1)
  let b := view p x t
  stopped (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)

variable {p : CTS.Program} {t e : Nat} {x : Row} {w : Word} {r : Int}

theorem updateView (g : 0<t) (x : Row) (i : Int) :
    view p x t i=step (view p x (t-1)) (velocity p t+i) := by
  cases t with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel,step,view,run,velocity]
    rw [show path p t+(path p (t+1)-path p t+i-1)=path p (t+1)+i-1 by omega,
      show path p t+(path p (t+1)-path p t+i)=path p (t+1)+i by omega,
      show path p t+(path p (t+1)-path p t+i+1)=path p (t+1)+i+1 by omega]

theorem sound (h : seen p x t=true) : 0<t ∧ velocity p t=0 := by
  have g : 0<t := by
    by_cases d : t=0
    · simp [seen,d] at h
    omega
  refine ⟨g,?_⟩
  have a := speed p (t-1)
  rw [Nat.sub_add_cancel g] at a
  by_cases y : velocity p t=0
  · exact y
  have u : velocity p t=1 := by unfold velocity at *;omega
  simp only [seen,if_neg (Nat.ne_of_gt g),updateView (p:=p) g x 0,
    updateView (p:=p) g x 1,updateView (p:=p) g x 2,u] at h
  have z := noStep (view p x (t-1) 0) (view p x (t-1) 1) (view p x (t-1) 2)
    (view p x (t-1) 3) (view p x (t-1) 4)
  exact False.elim (Bool.false_ne_true (z.symm.trans h))

theorem identifies (g : 0<t) (v : velocity p t=0)
    (d : view p x t 0≠view p x t 1) : seen p x t=true := by
  simp only [seen,if_neg (Nat.ne_of_gt g)]
  apply steep _ _ _ _ _ _ _ d
  rw [updateView g,v]
  rfl

theorem incoming (g : 0<t) (h : path p t=r+↑t) (v : velocity p t=0) :
    seen p x t=stopped (bit x (t-1) r 0 1) (bit x (t-1) r 0 2) (bit x (t-1) r 0 3)
      (bit x (t-1) r 1 0) (bit x (t-1) r 1 1) (bit x (t-1) r 1 2) := by
  unfold velocity at v
  simp only [seen,if_neg (Nat.ne_of_gt g),view,bit,Ruler.frame,Nat.add_zero,Nat.sub_add_cancel g]
  congr 2 <;> omega

end Rule30.TrackFlag.Walk
