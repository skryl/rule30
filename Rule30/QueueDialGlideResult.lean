import Rule30.QueueDialGlidePath

/-! Exact Penta reports on one input-independent trajectory, including cofinally many retries. The external pulse timing is unbounded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit

theorem pair (p : CTS.Program) (w : Word) (n : Nat) (b : Bool) (v : Word)
    (y : flow p w n=b::v) :
    let t := next (stamp p w n) (skips p w n)
    let h := H p w n
    let x := stream p w
    let ref := rail (-↑(Penta.Path.lag t))
    (early x t h==ref)=b ∧ (late x t h==ref)=(!b) := by
  intro t h x ref
  have a : (early x t h==ref)=b := identified p w n b v y
  have g : early x t h≠late x t h := by unfold t;rw [arrived];exact crossed p w n
  refine ⟨a,?_⟩
  rw [←a,Bool.eq_not_of_ne g.symm]
  cases early x t h <;> cases ref <;> rfl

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
    ∃t k,reached source w n t h r ∧ observed source w n k b :=
  generated Penta.Pulse.timing.P u v b

theorem motion (t : Nat) :
    Penta.Path.site (t+1)=Penta.Path.site t ∨ Penta.Path.site (t+1)=Penta.Path.site t+1 :=
  Penta.Path.unit t

def reports (j : Nat) := ∃k,observed source (input p s) (tick j) k true

theorem valid (n t h r : Nat) :
    let w := input p s
    reached source w n t h r ↔ t=stamp source w n ∧ h=H source w n ∧ r=W source w n :=
  route source _ _ _ _ _ (fun j _ => live p s j)

theorem correct (j : Nat) :
    reports p s j ↔ (flow source (input p s) (tick j)).head?=some true :=
  heard source _ _ (live p s _)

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
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
