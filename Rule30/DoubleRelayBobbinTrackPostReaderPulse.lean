import Rule30.DoubleRelayBobbinTrackPostReaderHeader
import Rule30.DoubleRelayBobbinTrackPostReaderJobs
import Rule30.DoubleRelayBobbinTrackPostDovetailTile
import Rule30.PentaPulseRead

/-! One five-rule source, one computable assignment of trials to all CM2 jobs. Each job has its own literal eastern data. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Jobs

def payload (a : Job) := Penta.Pulse.input a.1 a.2
def accepts (a : Job) := Two.CM.Terminates a.1 a.2

def service : Dovetail.Service Job where
  source := Penta.Pulse.source
  payload := payload
  east a := east Penta.Pulse.source (payload a) 38
  period a := Reader.period Penta.Pulse.source (payload a)
  positive _ := Reader.positive _ _
  returns _ := Reader.periodic _ _ 38
  ongoing _ := Penta.Pulse.live _ _
  rank := Penta.Pulse.tick
  high := Penta.Pulse.tick_bound
  visit := visit
  fair := fair

theorem meaning (a : Job) (j : Nat) :
    heads service.source (service.payload a) (service.rank j)=true ↔
    (Fifo.line Penta.Pulse.source (payload a) (Penta.Pulse.tick j)).head?=some true := by
  change (Fifo.line Penta.Pulse.source (payload a) (Penta.Pulse.tick j)).headD false=true ↔ _
  cases Fifo.line Penta.Pulse.source (payload a) (Penta.Pulse.tick j) with
  | nil => decide
  | cons b w => cases b <;> simp

theorem reports (a : Job) :
    (∃j,heads service.source (service.payload a) (service.rank j)=true) ↔ accepts a :=
  (exists_congr (meaning a)).trans (Penta.Pulse.terminates a.1 a.2)

theorem permanent (a : Job) (h : accepts a) :
    ∃k,∀j,k≤j → heads service.source (service.payload a) (service.rank j)=true := by
  obtain ⟨k,g⟩ := (Penta.Pulse.permanent a.1 a.2).mpr h
  exact ⟨k,fun j l => (meaning a j).mpr (g j l)⟩

end Jobs

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
