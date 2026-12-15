import Rule30.TwoDuplexSignAlarm

/-!
An edit made during a calculation does not need its own detector
preload. The unused part of the actual stationary receiver is already
the right one for any guarded continuation that can first affect the
signal at its designated time.
-/
namespace Rule30.Two.Duplex.Signed
open Ruler Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Alarm

variable {x y : Row} {n t u : Nat}

def fitted (x : Row) (n : Nat) := mount x (src n) n
def guarded (x : Row) (n : Nat) := frame x (8*n) (src n+1)=true

theorem fitted.upper (x : Row) (n t : Nat) (i : Int) (h : src n≤i) :
    frame (fitted x n) t i=frame x t i :=
  Ruler.same (a:=src n) (fun j l => by
    rw [fitted,mount.upper x _ _ _ l,Int.sub_add_cancel]) _ i h

theorem neutral (a : guarded x n) (b : guarded y n) (timeEq : t+u=8*n)
    (same : ∀ i, src n≤i → i<src n+2*u → frame x t i=frame y t i) :
    ∀ i<src n+2*u, frame (fitted x n) t i=frame (fitted y n) t i := by
  have finishEq := finish.bound n
  have h : n≤blocks n := by unfold finish at *;omega
  have high : ∀ i, src n≤i → i<src n+2*u →
      frame (fitted x n) t i=frame (fitted y n) t i := by
    intro i l r
    rw [fitted.upper _ _ _ _ l,fitted.upper _ _ _ _ l,same _ l r]
  have low (i : Int) (l : cut n≤i) (r : i<src n) :
      frame (frame (fitted x n) t) u i=frame (frame (fitted y n) t) u i := by
    rw [← add,← add,timeEq]
    exact ((mount.live a n (Nat.le_refl _) h).2.2 _ l r).trans
      ((mount.live b n (Nat.le_refl _) h).2.2 _ l r).symm
  have band (i : Int) (l : cut n≤i) (r : i<src n+2*u) :
      frame (fitted x n) t i=frame (fitted y n) t i := by
    by_cases z : src n≤i
    · exact high _ z r
    exact uniqueBand high low _ l (by omega)
  have stock (i : Int) (l : i<cut n) :
      frame (frame (fitted x n) t) (finish n-t) i=frame (frame (fitted y n) t) (finish n-t) i := by
    rw [← add,← add,show t+(finish n-t)=finish n by omega,frame,frame]
    exact (mount.stock x _ n _ (by unfold cut at l;omega)).trans
      (mount.stock y _ n _ (by unfold cut at l;omega)).symm
  intro i r
  by_cases l : cut n≤i
  · exact band _ l r
  exact unique (fun j lo hi => band _ lo
    (by unfold src line cut at *;omega)) stock i (by omega)

def resume (x : Row) (n t u : Nat) (b : Bool) :=
  let i := src n+2*u
  aim x (change (frame x t) i b) (i+1) t (2*u+1)

theorem resume.top (x : Row) (n t u : Nat) (b : Bool) (i : Int) (lo : src n≤i) :
    frame (resume x n t u b) t i=change (frame x t) (src n+2*u) b i := by
  by_cases e : i<src n+2*u+1
  · exact aim.correct _ _ _ _ _ _ (by omega) e
  rw [change,if_neg (by omega)]
  exact Ruler.same (a:=i) (fun j l => aim.outside _ _ _ _ _ _ (by omega)) _ _ (Int.le_refl _)

theorem continuation (a : guarded x n) (timeEq : t+u=8*n) (b : Bool)
    (g : frame (change (frame x t) (src n+2*u) b) u (src n+1)=true) :
    let y := resume x n t u b
    guarded y n ∧
    frame (fitted y n) t=change (frame (fitted x n) t) (src n+2*u) b ∧
    frame y (8*n) (src n)=frame (change (frame x t) (src n+2*u) b) u (src n) := by
  let y := resume x n t u b
  have above (i : Int) (l : src n≤i) :
      frame y (8*n) i=frame (change (frame x t) (src n+2*u) b) u i := by
    rw [← timeEq,add]
    exact Ruler.same (resume.top x n t u b) u _ l
  have h : guarded y n := (above _ (by omega)).trans g
  refine ⟨h,?_,above _ (Int.le_refl _)⟩
  funext i
  by_cases l : src n≤i
  · rw [fitted.upper _ _ _ _ l,resume.top _ _ _ _ _ _ l,change,change,fitted.upper _ _ _ _ l]
  have p (z : Int) (lo : src n≤z) (hi : z<src n+2*u) : frame y t z=frame x t z := by
    rw [show y=resume x n t u b from rfl,resume.top _ _ _ _ _ _ lo,change,if_neg (by omega)]
  rw [change,if_neg (by omega)]
  exact neutral h a timeEq p i (by omega)

end Rule30.Two.Duplex.Signed
