import Rule30.QueueDialSparkBeat

/-! The tuned reference sits in the same initial row as the literal program and its input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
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
open Ruler.Logic (delta step_delta)
open Flare.Copy (flip)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Device
variable (a : Device)

def repeats := a.scale*(a.k+1)
def duration := 2^(a.k+2)*a.repeats
def ticks := a.half+a.period*a.duration+Parity.weight a.x
def site := port a.ticks 0
def pin := entry a.ticks 0

theorem power : a.period=2^a.level := Flare.Focus.power _
def panel := Landing.clock a.board a.index a.ticks 0 a.level a.power
def seed := a.panel.x
def line := Landing.source a.board a.index a.ticks 0

theorem place : a.panel.tap a.index=a.pin := Landing.address ..
theorem east : a.pin+↑a.ticks=a.site := by rw [site,pin,entry,Int.sub_add_cancel]

private theorem boarded (q : Clock) (k t r : Nat) (e : q.P=2^r) :
    (Landing.clock q k t 0 r e).x=Landing.board q k t 0 := rfl

theorem boardEq : a.seed=Landing.board a.board a.index a.ticks 0 :=
  boarded a.board a.index a.ticks a.level a.power

theorem stage : a.seed=Solo.Gate.stage a.ticks 0 a.line := a.boardEq

theorem sweep (s : Nat) (i : Int) (l : a.pin≤i) :
    frame a.seed s i=frame a.board.x s (i-a.pin+a.board.tap a.index) := by
  rw [a.boardEq,Landing.same _ _ _ _ _ _ l];rfl

theorem sample (s : Nat) : run a.seed s (a.pin+↑s)=frame a.board.x s (a.board.tap a.index) := by
  have y := a.sweep s a.pin (Int.le_refl _)
  rw [Int.sub_self,Int.zero_add] at y
  exact y

theorem first : a.seed a.pin=false := by
  have y := a.sample 0
  rw [Int.natCast_zero,Int.add_zero,run,Ruler.origin,a.rank] at y
  exact y.trans a.done.off

theorem traces (t m : Nat) (l : 2*t+2≤a.k) :
    run a.seed (a.half*m+t) (a.pin+↑(a.half*m+t:Nat))=
      (decide (t%2=1) ^^ decide (m%2=1)) := (a.sample _).trans (a.train t m l)

theorem late (h : a.active) : run a.seed a.ticks a.site=(!vote a.x) := by
  have z : a.ticks=a.half*(1+2*a.repeats)+Parity.weight a.x := by
    rw [ticks,duration,half,index,show a.k+2=a.k+1+1 from rfl,Nat.pow_succ _ (a.k+1),
      Nat.mul_add,Nat.mul_one,Nat.mul_assoc (2^(a.k+1)),Nat.mul_assoc a.period]
  rw [←a.east,z,a.traces _ _ (by have := h.2;have := Parity.bound a.x;omega),
    decide_eq_true (by omega : (1+2*a.repeats)%2=1),Bool.xor_true,Portal.parity,Parity.odd]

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
  have y := translated a.board a.index a.ticks a.level a.power i l
  exact y.trans (a.same _ (by change (1:Int)≤1+(i-a.panel.d);omega))

theorem literal (i : Nat) (l : i<a.rail.length) :
    a.seed (a.panel.d+↑i)=a.rail[i] := by
  rw [a.copy _ (by omega),show a.panel.d+↑i-a.panel.d=↑i by omega]
  exact Factor.header _ i l

theorem boundary (i : Int) (l : a.panel.d+↑a.rail.length<i) : a.seed i=false := by
  rw [a.copy _ (by omega)]
  exact HeadSplit.above a.rail.length (Watched.pack a.rail) _ (by omega)

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
