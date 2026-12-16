import Rule30.QueueDialSkateVeto

/-! The travelling probes report each generated triple under common control widths and retain cofinal completeness on every compiled instance. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
open Gauge (root age rear)

theorem generated (P : Penta.Tape) (u v : Word) (b : Bool) :
    let p := Penta.Binary.source P
    let w := Gauge.Trial.raw (u++b::v)
    let n := Gauge.Trial.command u v.length
    let h := Gauge.Trial.headGauge P u v.length
    let r := Gauge.Trial.endGauge P u v.length
    ∃t,path p (root p w) (Gauge.scale p w) w n t h r ∧
      ∀c,race (h*2) (frame ((Bearing.code p).row w) (1+t+h*4))
        (frame ((Bearing.code p).row w) (1+t+h*6)) c ↔ c=b := by
  intro p w n h r
  have l : flow p w n=b::(!b)::false::(Gauge.Trial.generated v++Gauge.Trial.extra P u v) :=
    Gauge.Trial.cut P u v b
  have a : flow p w n≠[] := by rw [l];simp
  obtain ⟨t,g,_⟩ := Gauge.Trial.shared P u v b
  have f := (samePath p w n t h r (fun i e => Gauge.prior _ _ n a i (by omega))).mpr g
  refine ⟨t,f,?_⟩
  intro c
  have e := result _ _ _ _ _ _ a f c
  rw [l] at e
  exact e.trans (by simp [eq_comm])

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)

theorem family (u v : Word) (b : Bool) :
    let w := Gauge.Trial.raw (u++b::v)
    let n := Gauge.Trial.command u v.length
    let h := Gauge.Trial.headGauge Penta.Pulse.timing.P u v.length
    let r := Gauge.Trial.endGauge Penta.Pulse.timing.P u v.length
    ∃t,path source (root source w) (Gauge.scale source w) w n t h r ∧
      ∀c,race (h*2) (frame ((Bearing.code source).row w) (1+t+h*4))
        (frame ((Bearing.code source).row w) (1+t+h*6)) c ↔ c=b :=
  generated Penta.Pulse.timing.P u v b

def reports (j : Nat) := Skate.reports source (input p s) (tick j)

theorem valid (n t h r : Nat) :
    let w := input p s
    path source (root source w) (Gauge.scale source w) w n t h r ↔
      t=age source w n ∧ h=Gauge.front source w n ∧ r=rear source w n :=
  route source _ _ _ _ _ (fun i _ => live p s i)

theorem correct (j : Nat) :
    reports p s j ↔ (flow source (input p s) (tick j)).head?=some true :=
  Skate.correct source _ _ (live p s _)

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
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
