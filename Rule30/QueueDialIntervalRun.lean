import Rule30.QueueDialIntervalPhase

/-! The preliminary delay consumes a half turn for each remaining one and then the ordinary literal age. The physical runner has an unmodified period. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open TrackReturn (bisect finds)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Device
variable (a : Device)

def runner := Flare.Focus.age (Flare.Focus.age a.panel a.stride) a.epoch
def launch := Portal.timing a.scale (program a.P) (input a.W) a.k
def next := Portal.timing a.scale (program a.P) (input a.W) (a.k+1)
def early := a.pre+(a.launch+2^a.k)
def date := a.period*a.early
def point := a.pin+↑a.date

theorem tap : a.runner.tap a.index=a.pin := by
  rw [runner,location,location,a.place]

theorem visit (u : Nat) : a.runner.row u=frame a.seed (a.period*(a.pre+u)) := by
  rw [runner,aged,aged,←Nat.add_assoc,Nat.add_comm a.stride]
  rfl

private theorem mounted (q : Clock) (p : CTS.Program) (w : Word)
    (h : ∀i : Nat,∀l : i<(raw p++w).length,q.x (q.d+↑i)=(raw p++w)[i])
    (s e : Nat) : Binary.Loaded (Flare.Focus.age (Flare.Focus.age q s) e) p := by
  unfold Binary.Loaded Binary.table
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ g
  rw [List.getElem_ofFn]
  change (Flare.Focus.age q s).row e (q.d+↑i)=_
  rw [aged,Clock.fixed _ _ _ (by omega)]
  exact (h i (by rw [List.length_append];omega)).trans (List.getElem_append_left g)

theorem loaded : Binary.Loaded a.runner (program a.P) :=
  mounted a.panel (program a.P) (input a.mask) a.literal a.stride a.epoch

theorem routes (j u : Nat) :
    Portal.Route a.scale a.runner (shape (program a.P)) j u ↔
      live (program a.P) (input a.W) j ∧ u=Portal.timing a.scale (program a.P) (input a.W) j :=
  Portal.route _ (p:=program a.P) (w:=input a.W) a.loaded rfl j u

theorem fromLaunch :
    frame (a.runner.row a.launch) (a.period*2^a.k) (a.runner.tap a.index)=
      run a.seed a.date a.point := by
  change frame _ (a.runner.P*2^a.k) _=_
  rw [←Clock.add,a.visit,a.tap]
  rfl

theorem stamp (h : a.active) :
    a.epoch+a.launch=Portal.stamp a.scale a.k a.tape :=
  Portal.reaches _ (c:=a.runner) rfl (a.current h.2)

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
