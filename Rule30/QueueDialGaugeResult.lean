import Rule30.QueueDialGaugeVeto

/-! The fixed Penta table supports raw equal-control families as well as every compiled CM2 computation with arbitrary cofinal retries. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)

theorem family (u v : Word) (b : Bool) :
    let w := Trial.raw (u++b::v)
    let n := Trial.command u v.length
    let h := Trial.headGauge Penta.Pulse.timing.P u v.length
    let r := Trial.endGauge Penta.Pulse.timing.P u v.length
    ∃t,path source (root source w) (scale source w) w n t h r ∧
      ∀c,order (frame ((Bearing.code source).row w) (1+t+h*4))
        (frame ((Bearing.code source).row w) (1+t+h*6)) c ↔ c=b :=
  Trial.shared Penta.Pulse.timing.P u v b

theorem generated (u v : Word) (b : Bool) :
    Gauge.reports source (Trial.raw (u++b::v)) (Trial.date u v) ↔ b=true :=
  Trial.decision Penta.Pulse.timing.P u v b

def reports (j : Nat) := Gauge.reports source (input p s) (tick j)

theorem valid (n t h r : Nat) :
    let w := input p s
    path source (root source w) (scale source w) w n t h r ↔
      t=age source w n ∧ h=front source w n ∧ r=rear source w n :=
  route source _ _ _ _ _ (fun i _ => live p s i)

theorem correct (j : Nat) :
    reports p s j ↔ (flow source (input p s) (tick j)).head?=some true :=
  Gauge.correct source _ _ (live p s _)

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
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
