import Rule30.CopperGuardReedSlot
import Rule30.CopperGuardPostChorus
/-! One literal Pulse report, followed by an autonomously rearmed
receiver on a miss. Only the first test has a source interpretation.
The later tests are real, but need separate authentication. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open Penta
open GuardPost (visit schedule)
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (line)

variable (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat)

def tape := (Pulse.input p s).take (Pulse.tick j+1)
def wire := Chorus.pin Pulse.source Pulse.source (tape p s j) (Pulse.tick j) r false
def receiver := place (Chorus.time j r) (visit p s j r)
def sensor := mount (Chorus.time j r) (Observer.row Pulse.source (tape p s j))
  (visit p s j r) (wire p s j r)

theorem observed :
    run (Observer.row Pulse.source (tape p s j)) (visit p s j r) (wire p s j r)=true ↔
      Chorus.flag p s j := by
  have f := Chorus.valid Pulse.source Pulse.source (tape p s j) (Pulse.tick j) r false
  refine f.trans ?_
  have e := Chorus.samePrefix (Pulse.input p s) (Pulse.tick j) Pulse.timing.P
    (Nat.lt_succ_self (Pulse.tick j))
  change (line _ _ _).head?=some true ↔ (line _ _ _).head?=some true
  exact iff_of_eq (congrArg (fun z => z=some true) e)

theorem rawPulse :
    run (sensor p s j r) (visit p s j r) (receiver p s j r)=true ↔ Chorus.flag p s j := by
  rw [sensor,receiver,sent]
  exact observed ..

theorem hit :
    Column.Heartbeat.breaks (sensor p s j r) (deadline (Chorus.time j r)) ↔
      Chorus.flag p s j :=
  (firstTest _ _ (schedule p s j r).2).trans (observed ..)

theorem miss (v : ¬Chorus.flag p s j) :
    Rest (run (sensor p s j r) (visit p s j r+11)) (receiver p s j r-7) := by
  apply readyAgain
  exact Bool.eq_false_iff.mpr (mt (observed p s j r).mp v)

theorem allTests :
    Column.detects (sensor p s j r) ↔
    ∃k,input (run (sensor p s j r) (visit p s j r+11*k)) (receiver p s j r-7)=8 :=
  recurring _ _ (schedule p s j r).2

theorem separateRows (rounds : Nat → Nat) :
    (∃j,Column.Heartbeat.breaks (sensor p s j (rounds j))
      (deadline (Chorus.time j (rounds j)))) ↔ Two.CM.Terminates p s := by
  simp only [hit]
  exact Pulse.terminates p s

end Rule30.Copper.GuardReed
