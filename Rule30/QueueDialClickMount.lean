import Rule30.QueueDialClickRay

/-! The four alternatives share their reference clock. The western adapter accepts the moving bit with any eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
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
open Center.Reverse (word)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Device
variable (a : Device)

def base := shift a.ref a.offset
def repeats := a.scale*(a.k+1)
def duration := 2^(a.k+2)*a.repeats
def ticks := a.half+a.period*a.duration+7
def site := port a.ticks 0
def pin := entry a.ticks 0

theorem power : a.period=2^a.level := Flare.Focus.power _
def panel := Landing.clock a.base a.index a.ticks 0 a.level a.power
def seed := a.panel.x
def line := Landing.source a.base a.index a.ticks 0

theorem place : a.panel.tap a.index=a.pin := Landing.address ..
theorem east : a.pin+↑a.ticks=a.site := by rw [site,pin,entry,Int.sub_add_cancel]

private theorem boarded (q : Clock) (k t r : Nat) (e : q.P=2^r) :
    (Landing.clock q k t 0 r e).x=Landing.board q k t 0 := rfl

theorem board : a.seed=Landing.board a.base a.index a.ticks 0 :=
  boarded a.base a.index a.ticks a.level a.power

theorem stage : a.seed=Solo.Gate.stage a.ticks 0 a.line := a.board

theorem sweep (s : Nat) (i : Int) (l : a.pin≤i) :
    frame a.seed s i=frame a.ref.x (a.offset+s) (i-a.pin+a.rank) := by
  rw [a.board,Landing.same _ _ _ _ _ _ l,base,locationAt,Ruler.add];rfl

theorem sample (s : Nat) : run a.seed s (a.pin+↑s)=a.ray (a.offset+s) := by
  have y := a.sweep s a.pin (Int.le_refl _)
  rw [Int.sub_self,Int.zero_add] at y
  exact y

theorem first (h : a.active) : a.seed a.pin=false := by
  have y := a.sample 0
  rw [Int.natCast_zero,Int.add_zero,run] at y
  exact y.trans (a.clean h)

theorem late (h : a.active) : run a.seed a.ticks a.site=(!a.verdict) := by
  have z : a.offset+a.ticks=a.ref.P*2^(a.index+1)*a.repeats+
      (a.ref.P*2^a.index+(a.offset+7)) := by
    unfold ticks half duration index period;rw [←Nat.mul_assoc,show a.k+1+1=a.k+2 from rfl];omega
  rw [←a.east,a.sample,z,ray,rank,repeatAt,opposite]
  exact congrArg (!·) (a.xorGate h)

theorem warmEnd (h : a.active) : a.offset+a.warm=a.half :=
  Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt (a.before h)) a.upper)

theorem levelAt : a.panel.d=a.pin+(1-a.rank) := by
  change a.pin+(a.base.d-a.base.tap a.index)=_
  rw [base,locationAt];rfl

theorem literal (h : a.active) (i : Nat) (l : i<a.rail.length) :
    frame a.seed a.warm (a.panel.d+↑i)=a.rail[i] := by
  have y := a.rankBound
  have d := a.levelAt
  rw [a.sweep _ _ (by omega),a.warmEnd h,
    show a.panel.d+↑i-a.pin+a.rank=1+↑i by omega]
  change a.ref.row (2^a.index) (1+↑i)=_
  rw [Clock.fixed _ _ _ (by change (1:Int)≤_;omega)]
  exact Factor.header _ i l

theorem boundary (i : Int) (l : a.panel.d+↑a.rail.length<i) : a.seed i=false := by
  have y := a.rankBound
  have d := a.levelAt
  have e := a.sweep 0 i (by omega)
  rw [Ruler.origin,Nat.add_zero] at e
  rw [e]
  have r : ∀j≥i-a.pin+a.rank,a.ref.x j=(fun _ : Int => false) j := by
    intro j b
    exact HeadSplit.above a.rail.length (Watched.pack a.rail) _ (by omega)
  rw [Ruler.same r _ _ (Int.le_refl _)]
  have blank (t : Nat) : run (fun _ => false) t=(fun _ => false) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  rw [frame,blank]

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
