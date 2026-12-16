import Rule30.DoubleRelayBobbinTrackQuietAnchorNorPeriod

/-! Toggle the first western digit in the initial row. Only this
single site changes. For m+1 gate visits this agrees locally with
recompiling the entire controller for the new first operand. -/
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


def portC (k d : Nat) : Int := ↑(origin (depth k) d)

variable (m : Nat) (a b : Bool) (z : Nat) (c : Bool) (v : Word)
local notation "K" => level m
local notation "N" => depth K
local notation "D" => v.length+1
local notation "C" => portC K D
local notation "Z" => row K (c::v) a b z

theorem third : Z C=c := by
  rw [row,portC,List.length_cons,railShift,Int.sub_self,Watched.Control.center,
    painted m _ 0 (by omega),rule,FeedRail.insert,if_pos (by decide)]
  cases c <;> decide

theorem prestored :
    Z (C-1)=true ∧ Z C=c ∧ Z (Wave.portA K D)=a ∧ Z (Wave.portB K D)=b := by
  refine ⟨?_,third _ _ _ _ _ _,source K (c::v) a b z⟩
  rw [row,portC,List.length_cons,railShift,show ∀k : Nat,(↑k:Int)-1-↑k= -↑(1:Nat) by intros;omega,
    Watched.Control.left,painted m _ 1 (by omega),rule,FeedRail.insert,if_neg (by decide)]
  rfl

variable (r : Bool)
local notation "Y" => Fork.hit Z C r
local notation "W" => row K ((c ^^ r)::v) a b z

theorem amended (i : Int) (l : C-2*(m:Int)-1≤i) : Y i=W i := by
  by_cases h : i=C
  · rw [h,Fork.at_site,third,third]
  rw [Fork.hit,if_neg h,row,row,List.length_cons,List.length_cons,
    railShift,railShift,build,build]
  unfold portC at l h
  split
  · rw [painted m _ _ (by omega),painted m _ _ (by omega),rule,rule,
      FeedRail.insert,FeedRail.insert,if_neg (by omega),if_neg (by omega),List.length_cons,
      List.length_cons]
  rfl

theorem matched (j : Nat) (f : j≤m) (i : Int)
    (l : Wave.meet K D-↑j-2≤i) :
    run Y (N+j) i=run W (N+j) i := by
  apply light_cone
  intro t h _
  apply amended
  unfold portC
  unfold Wave.meet Fork.source at l
  omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
