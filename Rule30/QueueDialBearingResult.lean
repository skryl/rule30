import Rule30.QueueDialBearingReach

/-! Every Penta report and its phase-aligned retries are on one fixed row. Identifying a genuine visit remains external. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false

namespace Compiled
local notation "source" => Penta.Pulse.source
local notation "input" => Penta.Pulse.input
local notation "tick" => Penta.Pulse.tick
local notation "live" => Penta.Pulse.live
variable (p : Two.CM.Table) (s : Two.CM.State)

def row := (code source).row (input p s)
def reads (j r : Nat) :=
  run (row p s) (date source (input p s) (tick j) r) (point source (input p s) (tick j) r)

theorem launchAt (n : Nat) :
    let w := input p s
    let q := clock source w
    let a := openAt source w n
    ∃d,0<d ∧ a+d=openAt source w (n+1) ∧
        ∀t,q.Move (source).size (data source).length (q.row a) t ↔ t=d := by
  have u := live p s n
  cases e : flow source (input p s) n with
  | nil => exact False.elim (u e)
  | cons b v => exact move _ _ _ b v e

theorem placed (j r : Nat) (h : 200≤r) :
    let w := input p s
    let n := tick j
    let t := date source w n r
    let x := point source w n r
    r<t ∧ (↑t:Int)<2*x ∧ x<↑t ∧ angle x t=92 ∧
      (reads p s j r=true ↔ (flow source w n).head?=some true) := by
  intro w n t x
  refine ⟨after ..,speed _ _ _ r h,close ..,atAngle ..,?_⟩
  rw [reads,row,encoded]
  exact reported _ _ _ _ (live p s n)

theorem read (j r : Nat) :
    reads p s j r=true ↔ (flow source (input p s) (tick j)).head?=some true := by
  rw [reads,row,encoded]
  exact reported _ _ _ _ (live p s _)

theorem cofinal (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ reads p s j (200+rounds j)=true) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.retry p s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => read p s j _

theorem permanent :
    (∃i,∀j,i≤j → ∀r,reads p s j r=true) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (Penta.Pulse.permanent p s)
  constructor
  · rintro ⟨i,f⟩
    exact ⟨i,fun j l => (read p s j 0).mp (f j l 0)⟩
  rintro ⟨i,f⟩
  exact ⟨i,fun j l r => (read p s j r).mpr (f j l)⟩

end Compiled
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
