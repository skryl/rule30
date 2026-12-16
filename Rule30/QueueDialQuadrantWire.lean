import Rule30.QueueDialQuadrantSelect
import Rule30.TrackReturnTransfer

/-! The earliest ray sample drives every angular contact of this command. A diagnostic change on that ray reverses all of them. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


variable (p : CTS.Program) (w : Word) (n : Nat)
def front := atTime p w n 0
def origin := atCell p w n 0
def trace := run (bed p w) (front p w n)

theorem ahead (m : Nat) : front p w n<beat p w n m := by
  have := limits p w n m
  exact increasing p w n (by omega)

theorem carry (l : flow p w n≠[]) (m : Nat) (y : Row)
    (h : ∀i>origin p w n,y i=trace p w n i) :
    run y (beat p w n m-front p w n) (point p w n m)=y (origin p w n) := by
  have d := ahead p w n m
  have e : point p w n m=origin p w n+↑(beat p w n m-front p w n:Nat) := by
    change Bearing.ray p w n+↑(beat p w n m)=Bearing.ray p w n+↑(front p w n)+_
    omega
  rw [e]
  apply TrackReturn.transfer _ _ _ _ h
  rw [trace,←run_add,Nat.add_sub_of_le (by omega),←e]
  exact Bool.eq_iff_iff.mpr ((reads p w n l m).trans (raw p w n 0 l).symm)

theorem veto (l : flow p w n≠[]) (m : Nat) :
    let y := Flare.Copy.flip (trace p w n) (origin p w n)
    run y (beat p w n m-front p w n) (point p w n m)=(!read p w n m) := by
  intro y
  have h : ∀i>origin p w n,y i=trace p w n i := by
    intro i z
    rw [show y=Flare.Copy.flip _ _ from rfl,Flare.Copy.flip,if_neg (by omega)]
  rw [carry p w n l m y h]
  change Flare.Copy.flip _ _ _=_
  rw [Flare.Copy.flip,if_pos rfl]
  exact congrArg (!·) (Bool.eq_iff_iff.mpr ((raw p w n 0 l).trans (reads p w n l m).symm))

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
