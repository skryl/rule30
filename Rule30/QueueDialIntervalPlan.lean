import Rule30.QueueDialIntervalSearch

/-! The leading label contributes only one ordinary reference strobe. All other labels use independent half turns. The full appointment and the physical period depend only on sizes. -/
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

structure Device extends Test where
  b : Bool
  u : Word
  mask : Word

namespace Device
variable (a : Device)

def rail := raw (program a.P)++input a.mask
def ref := Factor.clock a.rail
def index := a.k+1
def period := a.ref.P
def level := Flare.Focus.orderOf a.rail
def scale := 2*a.U
def stride := 2^a.index*Parity.weight a.u
def start := startAt a.ref a.k+a.stride+a.b.toNat
def pre := a.epoch+a.stride
def base := Flare.Focus.age a.ref a.start
def duration := 2^(a.k+2)*(a.scale*(a.k+1))+1
def ticks := a.period*a.duration
def site := port a.ticks 0
def pin := entry a.ticks 0

theorem power : a.period=2^a.level := Flare.Focus.power _
def panel := Landing.clock a.base a.index a.ticks 0 a.level a.power
def seed := a.panel.x
def line := Landing.source a.base a.index a.ticks 0
def active := a.x=a.b::a.u ∧ a.Valid

theorem place : a.panel.tap a.index=a.pin := Landing.address ..
theorem east : a.pin+↑a.ticks=a.site := by rw [site,pin,entry,Int.sub_add_cancel]

theorem sample (s : Nat) :
    run a.seed (a.period*s) (a.pin+↑(a.period*s))=wave a.ref a.k (a.start+s) := by
  have v := Landing.sampled a.base a.index a.ticks 0 a.level a.power (Nat.le_refl _) (a.period*s)
  dsimp only at v
  rw [Landing.address] at v
  refine v.trans ?_
  change a.base.row s (a.base.tap a.index)=_
  rw [base,aged,location];rfl

private theorem translated (q : Clock) (k t r : Nat) (e : q.P=2^r)
    (i : Int) (l : (Landing.clock q k t 0 r e).d≤i) :
    (Landing.clock q k t 0 r e).x i=q.x (q.d+(i-(Landing.clock q k t 0 r e).d)) := by
  have y : q.tap k≤q.d := by unfold Fast.Clock.tap;omega
  let c := Landing.clock q k t 0 r e
  have d : c.d=entry t 0+(q.d-q.tap k) := rfl
  change c.d≤i at l
  change Landing.board q k t 0 i=q.x (q.d+(i-c.d))
  rw [Landing.board,Solo.Gate.upper _ _ _ _ (by omega),Landing.source]
  congr 1;omega

theorem copy (i : Int) (l : a.panel.d≤i) :
    a.seed i=a.ref.x (1+(i-a.panel.d)) := by
  have y := translated a.base a.index a.ticks a.level a.power i l
  change a.seed i=a.ref.row a.start (1+(i-a.panel.d)) at y
  exact y.trans (Clock.fixed _ _ _ (by change (1:Int)≤_;omega))

theorem literal (i : Nat) (l : i<a.rail.length) :
    a.seed (a.panel.d+↑i)=a.rail[i] := by
  rw [a.copy _ (by omega),show a.panel.d+↑i-a.panel.d=↑i by omega]
  exact Factor.header _ i l

theorem boundary (i : Int) (l : a.panel.d+↑a.rail.length<i) : a.seed i=false := by
  rw [a.copy _ (by omega)]
  exact HeadSplit.above a.rail.length (Watched.pack a.rail) _ (by omega)

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
