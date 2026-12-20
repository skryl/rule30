import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestCarry

/-!
A separate test isolates storage of the high digit in the active
counter. Reversing its raw value once has a permanent effect even
as autonomous carries keep toggling it. The low digit is unchanged.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
set_option maxRecDepth 6200
set_option maxHeartbeats 2700000

variable {x y : Row} {t s u : Nat} {q d : Bool}

theorem counterInvariant (g : Gauge x s) (h : Gauge y u)
    (e : Known (ray x s) (shaft false q d)) (f : Known (ray y u) (shaft false q (!d)))
    (k : Nat) :
    primary y (u+4*k)=primary x (s+4*k) ∧ secondary y (u+4*k)=(!secondary x (s+4*k)) := by
  induction k generalizing s u q d with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    rw [e.bits.1,e.bits.2,f.bits.1,f.bits.2]
    simp
  | succ k ih =>
    have a := g.turn e
    have b := h.turn f
    rw [show carry false q (!d)=(!carry false q d) by cases q<;>cases d<;>decide] at b
    rw [show u+4*(k+1)=u+4+4*k by omega,show s+4*(k+1)=s+4+4*k by omega]
    exact ih (g.later (by decide)) (h.later (by decide)) a b

theorem Fan.reuse (h : Fan x t false false) (k : Nat) :
    let s := poll t k
    let d := secondary x s
    let y := Guard.trial x s (132-↑s) (!d)
    y (132-↑s)=(!d) ∧ (∀j:Int,j≠132-↑s → y j=Rule30.run x s j) ∧
    ∀r:Nat,
      Rule30.run y (4*r) (44-↑(s+4*r:Nat))=primary x (s+4*r) ∧
      Rule30.run y (4*r) (132-↑(s+4*r:Nat))=(!secondary x (s+4*r)) := by
  obtain ⟨q,d,a⟩ := h.motion k
  have z : ∀q d,covers (shaft false q d) (outer false q) := by decide +kernel
  have g : Gauge x (poll t k) := by
    rw [show poll t k=t+(268+4*k) by unfold poll;omega]
    exact h.main.gauge (by omega)
  have b := (a.narrow (z q d)).replaceEnd (!d)
  have e : secondary x (poll t k)=d := a.bits.2
  refine ⟨if_pos rfl,fun _ hj=>if_neg hj,?_⟩
  intro r
  have w := counterInvariant g (g.edited (i:=132) (by decide) (!d)) a b r
  rw [Nat.zero_add,primary,secondary,location,location] at w
  rw [e]
  exact w

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
