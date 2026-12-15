import Rule30.DoubleTapePentReport
import Rule30.DoubleTapePentLiteral

/-! Every ten-command pass has a common stock window after 1118 ticks.
Two such starts must be aligned modulo 101, and cannot be 404 or
more ticks apart while the western part of the window still overlaps. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

open Quad (shield)
open Two.Feedback

structure Burst (x : Row) (q : State) : Prop where
  west : ∀ i<(-61:Int),x i=stock 0 i
  flag : x (-57)=false
  lane : Lane .right (frame x (wait q)) (wait q) (-810+(place q:Int))

variable {x y : Row} {q r : State} {t : Nat} {j : Int}

theorem burst (h : Impact 464 x y q) : Burst (shield 464 x) q := by
  refine ⟨h.low,?_,h.lane⟩
  rw [Quad.shield,if_neg (by unfold Quad.cells;omega),h.1 _ (by omega),fill]
  rfl

theorem clipped (h : Burst x q) (l : wait q≤t)
    (b : j-↑t < -810+(place q:Int)-9*↑((t-wait q)/10+1:Nat)+2) :
    run x t j=stock t (j-↑t) := by
  have e := (h.lane.right ((t-wait q)/10+1)).2 (t-wait q) (by omega) _ b
  rwa [←Ruler.add,show wait q+(t-wait q)=t by omega,frame,Int.sub_add_cancel] at e

private theorem bounds (q : State) : wait q≤158 ∧ 7242≤10*place q+9*wait q :=
  by decide +revert +kernel

theorem Burst.lower (h : Burst x q) (t : Nat) (hi : j≤ -800) :
    run x t j=stock t (j-↑t) := by
  obtain ⟨l,m⟩ := bounds q
  by_cases a : wait q≤t
  · exact clipped h a (by omega)
  have z : run x t j=run (stock 0) t j := light_cone (fun _ _ _ => h.west _ (by omega))
  have u := phase 0 t
  rw [Nat.zero_add] at u
  rw [z,←u,frame,Int.sub_add_cancel]

private theorem signature (u : Fin 101) :
    (∀ i : Fin 12,bit (95+(-820+i.val)+10*u.val)=bit (95+(-820+i.val))) → u.val=0 :=
  by decide +revert +kernel

theorem Burst.gap (a : Burst x q) (b : Burst y r)
    (same : ∀ j≥(-820:Int),run x t j=y j) :
    t=0 ∨ t=101 ∨ t=202 ∨ t=303 := by
  have e : t%101=0 := by
    apply signature ⟨t%101,by omega⟩
    intro i
    have s := same (-820+i.val) (by omega)
    rw [a.lower _ (by omega),b.west _ (by omega),stock,stock] at s
    dsimp only
    rw [bit.same (j:=95+(-820+i.val)+10*↑(t%101:Nat)) (i:=95+(-820+i.val-↑t)+11*t)
      (by omega)] at s
    simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero] at s
    exact s
  by_cases l : t<404
  · omega
  have u := bounds q
  have v := clipped a (t:=t) (j:= -57) (by omega) (by omega)
  rw [same _ (by omega),b.flag,stock,bit.same (j:=95-57) (by omega)] at v
  exact absurd v (by decide)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
