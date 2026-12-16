import Rule30.MovingReelFiniteRelease

/-! A finite bank and the indefinite loop share a full control prefix. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

open ForwardLoom.Braid.Bell110Dock.Cert (padding spacer spacerSafe)
open Two.Feedback

theorem finishGo.same (y : Row) : Pins finishGo 2733 (go y) := by
  let z := Holly.batch (Nine.landing false)
    (settle.load (Retry.load y))
  have h : Pins Nine.low 1024 (Nine.arm (Shuttle.span 120) z) := by
    intro i l u
    rw [Nine.arm,if_neg (by unfold Nine.rail Shuttle.span;omega)]
  have c : Pins (cold Nine.low) 2304 (cold (Nine.arm (Shuttle.span 120) z)) := by
    intro i l u
    rw [padding _ _ u,padding _ _ u]
    exact preserve spacerSafe h _ l u
  have p : Pins (Nine.Launch Nine.low) 2665 (east y) := by
    intro i l u
    apply batchSame _ Nine.outgoing u
    intro j r s
    change i+19*↑(19:Nat)≤j at r
    exact c _ (by omega) s
  have a : Pins (Holly.load spins (Nine.Launch Nine.low)) 2703 (Holly.load spins (east y)) := by
    intro i l u
    apply Holly.Home.loadSame _ u
    intro j r s
    change i+19*↑(2:Nat)≤j at r
    exact p _ (by omega) s
  exact preserve Shuttle.Dual.riseSafe a

theorem finalUnit.same (y : Row) : Pins finalUnit 2990 (unit y) :=
  preserve (device.safe false) (preserve promote.safe
    (Dense.pins (Shuttle.Dual.device (MovingReel.table Retry.table)).safe
      (Shuttle.socketSame (finishGo.same y))))

theorem controller.pins (k : Nat) : Pins (controller k) (speed*k+2990) feeder := by
  induction k with
  | zero =>
    intro i l u
    exact (finalUnit.same feeder i l u).trans (feeder.load _ u).symm
  | succ k ih =>
    rw [show speed*(k+1)+2990=speed+(speed*k+2990) by rw [Nat.mul_succ];omega]
    intro i l u
    exact (unit.same ih i l u).trans (feeder.load _ u).symm

end Finite
end Retry
end Rule30.MovingReel
