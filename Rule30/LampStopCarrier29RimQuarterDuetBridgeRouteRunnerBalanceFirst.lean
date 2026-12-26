import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalance

/-! The first twelve-site alarm selects a stored bit by
the computed depletion time. The proof excludes all earlier ticks. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 2700
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance
open Rearm (Machine West)
variable {x : Row} {s t : RingScan.Tape} {v : Bits} {n i k j r : Nat} {b c : Bool}

theorem shared (b c : Bool) (s : RingScan.Tape) :
    Agree (cell b (cell c s)) (stock b true) 8048 := by
  have u : Agree (cell c s) (stock b true) 715 := by
    rw [stock,returnInstall]
    intro _ l
    exact (if_pos l).trans (if_pos l).symm
  have y := cellLocal u b
  rw [stock,returnInstall]
  exact y

theorem copy (h : Machine x n k (cell b (cell c s))) (l : j≤7805) (r : Nat) :
    Tile.Mark.present (frame x r) (n+j) ↔
      Tile.Mark.present (frame (complete x n (stock b true)) r) (n+j) := by
  have a : Agree (West x n) (stock b true) 8048 := by rw [h.west];exact shared _ _ _
  unfold Tile.Mark.present
  exact forall_congr' fun i => forall_congr' fun e => by
    rw [Ruler.same (localCopy a) _ _ (by omega)]

theorem start (h : Machine x n k (cell b (cell c s))) :
    Machine (complete x n (stock b true)) n k (stock b true) :=
  Partial.finish (m:=8048) ⟨h.space,h.live,by rw [h.west];exact shared _ _ _⟩

theorem earlier (h : Machine x n k (cell b (cell c s))) (e : 66≤k) (l : r<7333) :
    ¬Tile.Mark.present (frame x r) (n+(473+r)) := by
  rw [copy h (by omega)]
  exact positive (start h) e l

theorem quiet (h : Machine x n 0 (cell b (cell c s))) (l : r<1019) :
    ¬Tile.Mark.present (frame x r) (n+(473+r)) := by
  rw [copy h (by omega)]
  exact low (start h) l

theorem alarm (h : Machine x n k (cell b (cell c s))) :
    Tile.Mark.present (frame x (1019+29*k)) (n+1492) := by
  rw [copy h (by omega)]
  exact high (start h)

theorem pairQuiet (h : Machine x n (133*(k+1)) (feed v i)) (l : r<14666) :
    ¬Tile.Mark.present (frame x r) (n+(473+r)) := by
  rw [unfoldFeed] at h
  by_cases u : r<7333
  · exact earlier h (by omega) u
  have y := debitCell h (safeAfter v i 0).fixed (by omega)
  unfold after at y
  rw [split v (i+1)] at y
  have z := earlier y (by omega) (r:=r-7333) (by omega)
  rw [←Ruler.add,show 7333+(r-7333)=r by omega,
      show n+7333+(473+(r-7333))=n+(473+r) by omega] at z
  exact z

theorem early (h : Machine x n (133*k) (feed v i)) (l : r<14666*k+1019) :
    ¬Tile.Mark.present (frame x r) (n+(473+r)) := by
  induction k generalizing x n i r with
  | zero =>
    rw [unfoldFeed] at h
    exact quiet h l
  | succ k ih =>
    by_cases z : r<14666
    · exact pairQuiet h z
    have y := ih (debitPair h) (r:=r-14666) (by omega)
    rw [←Ruler.add,show 14666+(r-14666)=r by omega,
        show n+14666+(473+(r-14666))=n+(473+r) by omega] at y
    exact y

theorem countDown (h : Machine x n (133*k) (feed v i)) (l : j≤k) :
    Machine (frame x (14666*j)) (n+14666*j) (133*(k-j)) (feed v (i+j)) := by
  induction j with
  | zero => simp [Ruler.origin];exact h
  | succ j ih =>
    have z := ih (by omega)
    rw [show k-j=k-(j+1)+1 by omega] at z
    have u := debitPair z
    rw [←Ruler.add,Nat.add_assoc n,Nat.add_assoc i] at u
    rw [Nat.mul_succ]
    exact u

end Product.Balance

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
