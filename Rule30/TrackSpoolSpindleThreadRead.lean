import Rule30.TrackSpoolSpindleThreadEnter

/-! Establish that the entrance is a genuine high-phase Reel lane. -/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
set_option maxRecDepth 10000
set_option maxHeartbeats 18000000
set_option Elab.async false

theorem plates : ∀i : Fin 78,head.testBit (548-i.val)=
    StripPlan.bits (Burst.program true true [true]) i.val := by
  decide +kernel

theorem Enter.read {x : Row} {j : Int} {b : Bool} (h : Enter x j b) :
    Burst.Ytape x (j+549) 1=Burst.capture [true] b ∧
    Burst.Ztape x (j+549) 1=Burst.result [true] b := by
  have u : StripPlan.Ready x (j+549) (Burst.program true true [true]) := by
    intro i l
    change i<78 at l
    rw [show j+549-1-↑i=j+↑(548-i:Nat) by omega,←h.1 _ (by omega)]
    exact plates ⟨_,l⟩
  exact Burst.high (a:=some b) (keep:=true) (P:=[true]) h.2 u

end Rule30.TrackSpool.Spindle.Thread
