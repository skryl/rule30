import Rule30.QueueDialSwingPath

/-! The same unedited Penta computation with a single fixed template and temporary signed walker. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (agrees seek first beats)
local notation "unitClock" => Portico.unit
namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)

def reports (j : Nat) :=
  let w := input p s
  report source (Portico.cap source w) (Cursor.root source w) (Cursor.initial source w) w (tick j)

theorem valid (n t : Nat) (h r : Int) :
    let w := input p s
    let j := Cursor.initial source w+3*n
    let q := unitClock source w
    path source (Portico.cap source w) (Cursor.root source w) (Cursor.initial source w) w n t h r ↔
      t=Gong.age source (Bearing.level source w) w n ∧ h=q.tap j ∧ r=q.tap (j+3*(flow source w n).length) :=
  (physical _ _ (live p s) ..).trans (Cursor.Compiled.valid p s n t h r)

theorem correct (j : Nat) :
    reports p s j ↔ (flow source (input p s) (tick j)).head?=some true :=
  result _ _ (live p s) _

theorem detected : (∃j,reports p s j) ↔ Two.CM.Terminates p s :=
  (exists_congr (correct p s)).trans (Penta.Pulse.terminates p s)

theorem cofinal (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ reports p s j) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.retry p s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => correct p s j

theorem permanent :
    (∃i,∀j,i≤j → reports p s j) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.permanent p s)
  exact exists_congr fun i => forall_congr' fun j => forall_congr' fun _ => correct p s j

end Compiled
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Swing
