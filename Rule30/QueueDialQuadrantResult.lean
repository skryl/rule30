import Rule30.QueueDialQuadrantWire

/-! One changing queue. All launches are in phase. The synchronized retry delays depend on the static clock and the calendar alone. -/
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

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)

def value (j m : Nat) :=
  let w := input p s
  let n := tick j
  run (Bearing.Compiled.row p s) (beat source w n m) (point source w n m)

theorem correct (j m : Nat) :
    value p s j m=true ↔ (flow source (input p s) (tick j)).head?=some true := by
  simp only [value,Bearing.Compiled.row,Bearing.encoded]
  exact reads _ _ _ (live p s (tick j)) m

theorem routed (n t : Nat) :
    let w := input p s
    let q := meter source w
    route q (source).size (data source).length (start source w 0) n t ↔ t=start source w n :=
  running _ _ _ (live p s) t

theorem positioned (j m : Nat) (h : m<count (tick j)) :
    let w := input p s
    let n := tick j
    let t := instant source w n
    let x := point source w n m
    let u := beat source w n m
    t%143=1 ∧ t<u ∧ u<instant source w (n+1) ∧
      (↑u:Int)<2*x ∧ x<↑u ∧ Bearing.angle x u=92 ∧
      (value p s j m=true ↔ (flow source w n).head?=some true) := by
  intro w n t x u
  have a := active source w n (live p s n) m h
  have z := coordinates source w n (pick source w n m) (by have := limits source w n m;omega)
  exact ⟨synchrony ..,a.1,a.2,z.1,z.2,angle ..,correct ..⟩

theorem capacity (j : Nat) : j<count (tick j) := by
  have x := Penta.Pulse.tick_bound j
  exact Nat.lt_of_le_of_lt (show j≤3*tick j by omega) Nat.lt_two_pow_self

theorem cofinal (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ value p s j (rounds j%count (tick j))=true) ↔
      Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.retry p s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => correct p s j _

theorem permanent :
    (∃i,∀j,i≤j → ∀m,m<count (tick j) → value p s j m=true) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.permanent p s)
  constructor
  · rintro ⟨i,f⟩
    exact ⟨i,fun j l => (correct p s j 0).mp (f j l 0 (many _))⟩
  rintro ⟨i,f⟩
  exact ⟨i,fun j l m _ => (correct p s j m).mpr (f j l)⟩

end Compiled
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
