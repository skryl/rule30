import Rule30.QueueDialClickEdge

/-! Every ordinary time shift preserves the clock, period and tap locations. -/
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

def shift (q : Clock) (r : Nat) : Clock where
  x := frame q.x r
  d := q.d
  P := q.P
  E := q.E
  H i l := by
    rw [←Ruler.add,Nat.add_comm,Ruler.add]
    exact Ruler.same q.H r _ l
  B j := q.distance j
  L j := by
    rw [←Ruler.add,Nat.add_comm,Ruler.add]
    exact (Ruler.front (q.change j) r).1

theorem locationAt (q : Clock) (r j : Nat) : (shift q r).tap j=q.tap j := by
  apply ((shift q r).change j).unique
  change Rightmost (frame (frame q.x r) (q.P*2^j)) (frame q.x r) (q.tap j)
  rw [←Ruler.add,Nat.add_comm,Ruler.add]
  exact Ruler.front (q.change j) _

theorem opposite (q : Clock) (j r : Nat) :
    frame q.x (q.P*2^j+r) (q.tap j)=(!frame q.x r (q.tap j)) := by
  rw [Ruler.add]
  exact Bool.eq_not_of_ne (Ruler.front (q.change j) _).1

theorem repeatAt (q : Clock) (j r m : Nat) :
    frame q.x (q.P*2^(j+1)*m+r) (q.tap j)=frame q.x r (q.tap j) := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ m ih =>
    rw [show q.P*2^(j+1)*(m+1)+r=q.P*2^j+(q.P*2^j+(q.P*2^(j+1)*m+r)) by
      rw [Nat.mul_succ,Nat.pow_succ,←Nat.mul_assoc q.P (2^j) 2];omega,
      opposite,opposite,Bool.not_not,ih]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
