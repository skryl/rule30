import Rule30.BobbinLaceMarkDate
import Rule30.QueueVetoCompareSimulation
import Rule30.QueueVetoClashRows

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! One finite-patch encoder with constant periodic exteriors.
Both the hardware test and the initial source tape use the input
pairs. Neither is supplied with the head, length or stopping time. -/
open QueueVeto.Compare (Board)
open QueueVeto.Clash (flatten decode)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal.Repetition (Failed)
open Watched (alarm)

def encoding (k : Nat) := Board.encode (fun w => board (decode w) k)
def row (u : Pairs) (k : Nat) := (encoding k).row (flatten u)
def Stops (u : Pairs) := ∃j,line source (input u) j=[]

variable (u : Pairs) (k : Nat)

theorem installed : row u k=(board u k).row := by
  rw [row,encoding,Board.encoded,QueueVeto.Clash.original]

theorem certificate : (board u k).Witness (input u) where
  toMatches := matchesAt u k
  sound i h := (agrees u).mpr ((exactEnd u i).mp h).1
  deadline g := by
    have h := (agrees u).mp g
    exact ⟨endAt u.length,through u _ (fun _ => Nat.le_refl _),
      (exactEnd u _).mpr ⟨h,Nat.le_refl _⟩,later u k h⟩

theorem simulates : Board.simulation.Rel (CTS.initial source (input u)) (row u k) := by
  rw [installed]
  exact (certificate u k).begins

theorem detector : alarm.eventually (row u k) ↔ Stops u := by
  rw [installed,Board.decision,Stops,empty,←agrees];rfl

theorem heartbeat : Failed (run (row u k)) 0 ↔ Stops u := by
  rw [installed,Board.heartbeat,Stops,empty,←agrees];rfl

theorem report (h : same u) (a : k<2^(20*u.length+9)) :
    let b := board u k
    b.trigger+72<Board.commandAt (input u) (index u.length+1) ∧
    Board.commandAt (input u) (endAt u.length)<b.due ∧
    Watched.Control.First (row u k) b.due := by
  rw [installed]
  exact ⟨inTime u k h a,later u k h,(board u k).report ((agrees u).mpr h)⟩

theorem quietGrowth (h : ¬same u) (t : Nat) :
    ¬alarm.fires (run (row u k) t) ∧ line source (input u) t≠[] ∧
    (read (input u) (stamp (input u) (4+3*t))).ones.length=10*errors u+t*(5*errors u) := by
  have e := mt (empty u).mp h
  exact ⟨fun a => e ((detector u k).mp ⟨t,a⟩),fun a => e ⟨t,a⟩,rising u t⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
