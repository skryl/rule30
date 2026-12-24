import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismSensor

/-!
A finite table for one shared control. The only inputs are local bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

/-- Both position counters live in the path, never in the control. -/
inductive Mode
  | gate (way : Fin 19)
  | wait (probe : Fin 19)
  | back
  | hear (pulse : Fin 6)
deriving DecidableEq

structure Move where
  out : Mode
  r : Nat
  t : Nat

def Mode.offset : Mode → Point
  | .gate _ => GuardRun.gate
  | _ => Dwell.pin

def direction (k : Fin 6) : Fin 19 :=
  if k.val=1 then 2 else if k.val=2 then 3 else
    if k.val=3 then 18 else if k.val=4 then 12 else 6

def boot (d : Nat) : Move :=
  ⟨.gate 0,start d,24686*start d+half d⟩

def proceed (h : Fin 19) : Move :=
  ⟨.gate h,21-h.val,24686*(21-h.val)+h.val⟩

def first (d : Nat) : Move :=
  ⟨.wait 1,Dwell.stride d+1,24686*(Dwell.stride d+1)-42⟩

def roll (d : Nat) : Move :=
  ⟨.wait 1,Dwell.stride d-17,24686*(Dwell.stride d-17)-6⟩

def strideTo (u : Mode) : Move := ⟨u,1,24684⟩

def receive (d : Nat) (k : Fin 6) : Move :=
  ⟨.hear k,Dwell.span d*6,24686*(Dwell.span d*6)⟩

def relaunch (d : Nat) (k : Fin 6) : Move :=
  let h := direction k
  let r := (21-h.val)*Beacon.skip d-Dwell.span d*(6*k.val)
  ⟨.gate h,r,24686*r+h.val*Beacon.skip d⟩

/-- Only the guard reads two adjacent cells. On return only the second
arm is read. The incoming bits never come from separate arms. -/
def select (d : Nat) (x y : Bool) : Mode → Option Move
  | .gate h =>
    if x && y then some (if h.val=0 then boot d else proceed h)
    else if x then some (first d) else none
  | .wait k =>
    if x then some (strideTo .back)
    else if a : k.val<18 then some (strideTo (.wait ⟨k.val+1,by omega⟩)) else some (roll d)
  | .back =>
    if x then some (strideTo .back) else some (receive d 1)
  | .hear k =>
    if x then some (receive d ⟨(k.val+1)%6,Nat.mod_lt _ (by decide)⟩)
    else some (relaunch d k)

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
