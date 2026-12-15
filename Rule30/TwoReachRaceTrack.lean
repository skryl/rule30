import Rule30.TwoReachRaceJoint
import Rule30.TwoFiveVelocityDuration

/-!
Transport intermediate observations from a full tape to a truncated
one, even when the selection bit is deliberately inverted at readout.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five
open Routing.Op (LeftEq)

def Track (x y : Row) (w : Nat) := ∀ i : Int, -(w:Int)≤i → x i=y i

namespace Track
variable {x y : Row} {w : Nat} {r : Router} {a : Rearm.Command}

theorem after {n t : Nat} (h : Track x y (n+w)) :
    Track (Guarded.after x t n) (Guarded.after y t n) w := by
  intro i lo
  exact Ruler.same h _ _ (by omega)

theorem frame (h : Track x y w) (n : Nat) (i : Int) (l : -(w:Int)+19*n≤i) :
    Recurrent.frame x n i=Recurrent.frame y n i := by
  have f := Ruler.same h (13*n) (i-19*n) (by omega)
  rwa [Ruler.frame,Ruler.frame,show i-19*↑n+↑(13*n:Nat)=i-6*n by omega] at f

theorem seen (h : Track x y (r.cells+w)) (g : r.Seen y) : r.Seen x := by
  have l := h 0 (by omega)
  have cells : r.cells=19*(8+r.device.cost+10)+2 := rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [l,h.frame _ _ (by omega)]
    exact g.input _ hi
  · intro i hi
    rw [l,h.frame _ _ (by omega)]
    exact g.output _ hi
  · intro i hi
    rw [l,Router.gate,h.frame _ _ (by unfold Router.turns;omega)]
    exact g.tested _ hi
  rw [l,Router.gate,h.frame _ _ (by unfold Router.turns;omega)]
  exact g.wire

theorem router (h : Track x y (r.cells+w)) (e : Bool) :
    Track (r.exit x e) (r.exit y e) w := by
  apply after
  intro i lo
  have v : r.gate x i=r.gate y i := h.frame _ _ (by unfold Router.cells;omega)
  cases e <;> simp [Port.probe,Recurrent.toggle,v]

theorem step {z : Row} (h : Track x y (a.cells+w)) (l : LeftEq y (Rearm.tile a z))
    (g : y 1=true) : Rearm.Step (Rearm.align x a) a := by
  apply Rearm.Loaded.step
  apply Rearm.present
  · intro i lo hi
    rw [Rearm.align,Rotor.Front.shift,h _ (by rw [Rearm.width];omega),l _ (by omega),
      Rearm.tile,Rotor.Front.shift,show i+ -Rearm.pin a.count+Rearm.pin a.count=i by omega]
    exact FromRay.high _ _ _ _ _ lo
  rw [Rearm.align,Rotor.Front.shift,show Rearm.pin a.count+1+ -Rearm.pin a.count=1 by omega,
    h _ (by omega),g]

end Track

end Rule30.Two.Reach.Race.Timed
