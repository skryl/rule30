import Rule30.DoubleRelayBobbinTrackQuietAnchorNorStage
import Rule30.RayPeriod

/-! At selected launch depths the initial rail is already the
desired output rail on a finite interval. This interval contains
the entire western part of the cone for m+1 gates. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report)
open Watched.Control.FeedRail renaming shift → railShift
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
open Wave (depth seed law turn)
open Fork (budget due origin extent)


def level (m : Nat) := 2^(2*m+2)-4

theorem depth_level (m : Nat) : depth (level m)=2^((m+2)+(m+2)) := by
  have f := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤2*m+2)
  rw [show m+2+(m+2)=2*m+2+2 by omega,Nat.pow_add]
  unfold depth Wave.sweep level
  omega

theorem restore (m : Nat) (p : Rail) (j : Int) (l : -2*(m:Int)-1≤j) :
    Ruler.frame (build p 2) (depth (level m)) j=build p 2 j := by
  have b : ∀j≥(3:Int),build p 2 j=false := by
    intro i hi
    rw [build,if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 2<2^2)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [depth_level]
  have f := RayPeriod.blank b (m+2) (m+2) (Nat.lt_two_pow_self) 0 j (by omega)
  rwa [Nat.zero_add,Ruler.origin] at f

theorem plain (m : Nat) (p : Rail) (i : Nat) (l : i≤2*m+1) :
    wire 2 (depth (level m)) p i=p i := by
  have g := congrFun (Ray.across 2 (depth (level m)) p) (-↑i)
  rw [Watched.Control.left] at g
  rw [←Watched.Control.left (wire 2 (depth (level m)) p) 2 i,←restore m _ _ (by omega)]
  exact g

theorem painted (m : Nat) (u : Word) (i : Nat) (l : i≤2*m+1) :
    west (level m) u i=compile (program u) (Fork.back (budget (depth (level m)) u.length)) i :=
  plain m _ i l

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
