import Rule30.QueueDialPorticoRoute

/-! Apply the untimed moving guard at genuine Penta openings. The observer still has to identify those openings. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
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

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)

def reports (j : Nat) :=
  let w := input p s
  let n := tick j
  signal source w n (frame (Bearing.Compiled.row p s) (instant source w n))

theorem path (n t : Nat) :
    let w := input p s
    let q := meter source w
    route q (source).size (data source).length w.length (width source) (start source w 0) n t
      ↔ t=start source w n :=
  routed _ _ n (live p s) t

theorem correct (j : Nat) :
    reports p s j ↔ (flow source (input p s) (tick j)).head?=some true := by
  simp only [reports,Bearing.Compiled.row,Bearing.encoded,←physical]
  exact result _ _ _ (live p s (tick j))

theorem cofinal (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ reports p s j) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.retry p s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => correct p s j

theorem permanent :
    (∃i,∀j,i≤j → reports p s j) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.permanent p s)
  exact exists_congr fun i => forall_congr' fun j => forall_congr' fun _ => correct p s j

end Compiled
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
