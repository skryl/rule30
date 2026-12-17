import Rule30.TraceShiftEdge
import Rule30.ClockPipelineChange

/-!
The target is an ordinary cell. Reversing the incoming digit alone
at its arrival tick reverses the actual target at the following
tick. Later digits use the same pair of target rays.
-/
namespace Rule30.TraceShift.Edge
open Ruler (frame)
open Clock (Tap)
open ClockPipeline (change)

variable {x : Row} {i j k p q : Nat}

theorem spaced (a : Tap x p i) (b : Tap x q j) (l : i<j) : i+1<j := by
  by_cases r : j=i+1
  · let t := max ((i-1)*p) ((j-1)*q)
    have z (u : Nat) (v : t≤u) := b.guard (t:=u)
      (Nat.le_trans (Nat.le_max_right _ _) v)
    have c := z t (by omega)
    have d := z (t+p) (by omega)
    have e := a.flip t (Nat.le_max_left ..)
    rw [show (j:Int)-1=i by omega] at c d
    rw [c,d] at e
    contradiction
  omega

theorem ordered (a : Tap x p i) (b : Tap x q j) (l : i<j) (k : Nat) :
    arrival k i<arrival k j := by
  have := spaced a b l
  unfold arrival age;omega

theorem replacement (x : Row) (a : Int) (u : x (a-1)=false) :
    frame (change x a) 1 (a-2)= !(frame x 1 (a-2)) := by
  have g : change x a (a-1)=false := by rw [change,if_neg (by omega),u]
  rw [gate _ _ g,gate _ _ u,change,change,if_neg (by omega),if_pos rfl]
  cases x (a-2) <;> cases x a <;> rfl

theorem effect (h : Tap x p j) (l : (j-1)*p≤arrival k j) :
    let t := arrival k j
    let a := address k j+t
    run (change (run x t) a) 1 (a-1)= !(run x (t+1) (a-1)) := by
  let t := arrival k j
  let a := address k j+↑t
  have u : run x t (a-1)=false := by
    rw [show a-1=address k j-1+↑t by unfold a;omega]
    exact guard h l
  have r := replacement (run x t) a u
  rw [frame,frame,show a-2+↑(1:Nat)=a-1 by omega,←run_add] at r
  exact r

end Rule30.TraceShift.Edge
