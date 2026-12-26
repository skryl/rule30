import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceSelect
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerDrift

/-! Exact raw western periods from the first site,
including the initial six-tick phase. No transient or large upper
bound is needed. The program may be any periodic sequence. -/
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
set_option maxRecDepth 2500
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (West)
variable {u : List Op} {d i j : Nat}

theorem westPeriod (u : List Op) (d : Nat) :
    drop (Wall.supplyAt 0 (supply u d)) (width u*29)=Wall.supplyAt 0 (supply u d) := by
  have a := @Crossing.install u (supply u d)
  rw [←returnInstall] at a
  exact Crossing.spatial a (idleStock u d 0)

theorem directPeriod (p q : Bool) :
    drop (Wall.supplyAt 0 (stock p q)) 212657=Wall.supplyAt 0 (stock p q) := by
  have a := westPeriod (direct p q) 67
  rw [(schedule p q).2.2.1] at a
  exact a

namespace Balance

theorem passage (v : Bits) (i j : Nat) :
    Crossing (feed v i) (feed v (i+j)) (14666*j) (10780*j) := by
  induction j with
  | zero =>
    intro x n _ e f
    simp only [Nat.mul_zero,Ruler.origin]
    exact ⟨e,f⟩
  | succ j ih =>
    have a (b : Bool) (s : RingScan.Tape) : Crossing (cell b s) s 7333 5390 := by
      have h : Crossing (cell b s) s (width (direct b true)) (time (direct b true)) :=
        Crossing.install _ _
      rw [(schedule b true).2.1,(schedule b true).2.2.1] at h
      exact @h
    have z : Crossing (feed v (i+j)) (feed v (i+j+1)) 14666 10780 := by
      rw [unfoldFeed v (i+j)]
      exact Crossing.thenRun (a _ _) (a _ _)
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc i]
    intro x n l e f
    exact Crossing.thenRun ih z l e f

theorem period {v : Bits} (h : ∀i,v (i+d)=v i) :
    drop (Wall.supplyAt 0 (feed v 0)) (14666*d*29)=Wall.supplyAt 0 (feed v 0) := by
  have a : Crossing (feed v 0) (feed v (0+d)) (14666*d) (10780*d) := passage _ _ _
  rw [shift h] at a
  exact Crossing.spatial a (safe _ _ _)

theorem west {v : Bits} (h : ∀i,v (i+d)=v i) (w : List Bool) (b : Bool)
    (i : Int) (e : i≤ -2) :
    row v w b i=row v [] false i ∧ row v w b (i-↑(14666*d*29:Nat))=row v w b i := by
  rw [row,row,row,if_pos e,if_pos e,if_pos (by omega)]
  have a := congrFun (period h) (-i-2).toNat
  rw [drop] at a
  rw [show (-(i-↑(14666*d*29:Nat))-2).toNat=14666*d*29+(-i-2).toNat by omega]
  exact ⟨rfl,a⟩

theorem east (v : Bits) (w : List Bool) (b : Bool) (i : Int)
    (l : 19+↑(715*(pins w).length:Nat)≤i) : row v w b i=Wall.eastern 0 i := by
  rw [row,if_neg (by omega)]
  have y := Tile.Board.right Tile.Board.ordinary b (length w) i l
  rw [Tile.Board.seed,if_neg (by omega)] at y
  exact y

theorem fixedBackgrounds (w : List Bool) (b : Bool) :
    (∀i≤(-2:Int),row parity w b i=row parity [] false i ∧
      row parity w b (i-850628)=row parity w b i) ∧
    ∀i : Int,19+↑(715*(pins w).length:Nat)≤i → row parity w b i=Wall.eastern 0 i := by
  exact ⟨west (d:=2) (fun i => by unfold parity;rw [decide_eq_decide];omega) w b,
    east _ _ _⟩

end Balance
end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
