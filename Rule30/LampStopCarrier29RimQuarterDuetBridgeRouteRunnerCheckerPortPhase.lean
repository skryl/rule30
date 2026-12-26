import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortStation

/-! At most four identity jobs align the absolute right exterior.
The left background and the local detector are unchanged. -/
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
set_option maxRecDepth 7200
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

open LampStop.Quint
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)

namespace Station

def waitCount (w : List Bool) (n : Nat) := ((pins w).length+5-n%5)%5
def idle : Wire.Job := ⟨fun b _ => b,false⟩
def align (w : List Bool) (v : List Wire.Job) :=
  v ++ List.replicate (waitCount w v.length) idle
def install (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) :=
  row w j p q (align w v)
def boundary (w : List Bool) (j : Nat) (n : Nat) :=
  19+↑(715*(slots w j).length:Nat)-shift w (anchor w n+36)
def exterior (i : Int) := Wall.eastern 0 (i+24)

theorem aligned (w : List Bool) (v : List Wire.Job) :
    (align w v).length%5=(pins w).length%5 ∧ (align w v).length≤v.length+4 := by
  simp only [align,List.length_append,List.length_replicate,waitCount];omega

theorem unchanged (w : List Bool) (v : List Wire.Job) (b : Bool) :
    Wire.eval (align w v) b=Wire.eval v b := by
  rw [align,Wire.append]
  generalize waitCount w v.length=c
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.replicate_succ,Wire.eval]
    exact ih

theorem absolute (w : List Bool) (n : Nat) (h : n%5=(pins w).length%5) :
    shift w (anchor w n+36)%35=24 := by
  have u : (pins w).length%7=0 := by simp [pins,Rim.width];omega
  unfold shift mark event anchor Wire.Alarm.origin date ready event origin Wall.boot
    Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port HiddenTile.Buffer.center Dock.size Wire.Alarm.time
  omega

theorem fixed (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) :
    Past (install w j p q v)
      (Wire.Alarm.cutoff (date w (align w v).length) (align w v).length-4*↑(ready w)) ∧
    ∀i,boundary w j (align w v).length≤i → install w j p q v i=exterior i := by
  refine ⟨west _ _ _ _ _,?_⟩
  intro i l
  have e := absolute w _ (aligned w v).1
  unfold boundary at l
  rw [install,row,host,east _ _ _ _ _ _ _ (by omega),exterior,Wall.eastern,Wall.eastern]
  rw [show (i+shift w (anchor w (align w v).length+36)-↑(715*0:Nat)+1)%35=
    (i+24-↑(715*0:Nat)+1)%35 by omega]

theorem result (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) (t : Nat) :
    detector.fires (run (install w j p q v) t) ↔
      t=Dock.date (date w (align w v).length) ∧
        Wire.eval v (decide (0<427*j+w.count true+(p&&q).toNat))=true := by
  rw [install,alarm,unchanged]
  rfl

theorem complete (w : List Bool) (j : Nat) (p q : Bool) (v : List Wire.Job) :
    detector.eventually (install w j p q v) ↔
        Wire.eval v (decide (0<427*j+w.count true+(p&&q).toNat))=true := by
  rw [install,noTimer,unchanged]
  rfl

end Station

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
