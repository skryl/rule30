import Rule30.LampStopCarrier29RimQuarterDuetBridgeHome
import Rule30.LampStopCarrier29RimQuarterDuetBridgeEpoch

/-! Diagnose two physical interventions on the very same prepared
row. Flipping the distinguishing marker site changes the high, selected
bank and final alarm. Flipping the high too restores the final outcome.
The unedited route is the original orbit at every tick. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Launch
open Rearm (Machine)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)

def patch (b : Bool) (x : Row) (j : Int) : Row := fun i =>
  if b && i==j then !(x i) else x i
def earlyRow (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) (stamp : Bool) :=
  patch stamp (run (board K M c a w) (early K M)) (site K M c a (early K M) 9719)
def lateRow (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) (stamp force : Bool) :=
  patch force (run (earlyRow K M c a w stamp) 7) (site K M c a (trial K M) 9729)
def experiment (K M : Nat) (c : Controller) (a : Bank) (w : List Bool)
    (stamp force : Bool) (t : Nat) :=
  if t<early K M then run (board K M c a w) t
  else if t<trial K M then run (earlyRow K M c a w stamp) (t-early K M)
  else run (lateRow K M c a w stamp force) (t-trial K M)

variable {K M : Nat} {w : List Bool}

theorem bridgeTime (K M : Nat) : early K M+7=trial K M := by unfold early trial;omega

theorem original (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) (t : Nat) :
    experiment K M c a w false false t=run (board K M c a w) t := by
  have e : ∀x i,patch false x i=x := fun _ _ => rfl
  rw [experiment]
  split
  · rfl
  split
  · rw [earlyRow,e,←run_add,Nat.add_sub_of_le (by omega)]
  rw [lateRow,e,earlyRow,e,←run_add,←run_add,←Nat.add_assoc,bridgeTime,Nat.add_sub_of_le (by omega)]

theorem flip (K M : Nat) (c : Controller) (a : Bank) (x : Row) (t n : Nat) :
    patch true (home K M c a t x) (site K M c a t n)=home K M c a t (Sentry.flip x n) := by
  funext i
  rw [patch,home,home,Sensor.translate,Sensor.translate,Sentry.flip,site,
    Bool.true_and]
  simp only [beq_iff_eq]
  split <;> split <;> first | rfl | omega

theorem marked (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) (stamp : Bool) :
    earlyRow K M c a w stamp=
      home K M c a (early K M) (Mediator.atLabel (scene K M c a w) 9719 stamp) := by
  rw [earlyRow,full,early,Ruler.add,scene]
  cases stamp
  · rfl
  exact flip _ _ _ _ _ _ _

theorem high (K M : Nat) (c : Controller) (a : Bank) (w : List Bool) (stamp force : Bool) :
    lateRow K M c a w stamp force=
      home K M c a (trial K M) (Mediator.atHigh (scene K M c a w) 9719 stamp force) := by
  rw [lateRow,marked,shifted,bridgeTime]
  cases force
  · rfl
  exact flip _ _ _ _ _ _ _

theorem observed (c : Controller) (a : Bank) (h : fits K M w)
    (stamp force : Bool) (t : Nat) :
    detector.fires (experiment K M c a w stamp force t) ↔
      t=alarmDate K M c a ∧ result c a w stamp force=0 := by
  have l := delayed K M c a
  have e := bridgeTime K M
  rw [experiment]
  split
  · rw [alarm c a h]
    omega
  split
  · have g := (executes c a h stamp false).2.2
    change Machine (frame (frame (Mediator.atLabel (scene K M c a w) 9719 stamp) 7)
      (c.delay a)) _ _ _ at g
    rw [←Ruler.add] at g
    rw [marked,detects g (by unfold after;omega) t (by omega)]
    omega
  rw [high]
  exact detects (executes c a h stamp force).2.2 rfl t (by omega)

/-- A second diagnostic change restores the first outcome for every
controller and bank, even when the second count is large. -/
theorem restores (c : Controller) (a : Bank) (h : fits K M w) (t : Nat) :
    detector.fires (experiment K M c a w true true t) ↔
    detector.fires (run (board K M c a w) t) := by
  rw [observed c a h,alarm c a h]
  simp [result]

theorem directAlarm (h : fits K M w) (stamp force : Bool) (t : Nat) :
    detector.fires (experiment K M direct Epoch.identity w stamp force t) ↔
      t=alarmDate K M direct Epoch.identity ∧ live w=(stamp ^^ force) := by
  rw [observed _ _ h,result,Epoch.one]
  change (_ ∧ (live w ^^ stamp ^^ force).toNat=0) ↔ _
  cases live w <;> cases stamp <;> cases force <;> simp

end Adjust.Quarter.Duet.Bridge.Launch
end Rule30.LampStop.Carrier29.Rim
