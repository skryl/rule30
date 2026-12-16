import Rule30.QueueDialDuplexPort

/-! The same single voltage cell enables either diagnostic reversal. The witness used to check the QueueVeto.FuseTrack.altered column is auxiliary. The diagnostic itself changes one ordinary cell at the trial. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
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


open QueueVeto.FuseTrack (siteAt)
open Quick.Seven.Library.Steer.Back (repair restore)
local notation "pulse" => QueueVeto.FuseLine.pulse
local notation "firstAt" => QueueVeto.FuseLine.First

def trip (v : Nat → Bool) (t : Nat) : Prop :=
  2≤t ∧ v (t-2)=false ∧ v (t-1)=true ∧ v t=false

variable {x : Row} {T : Nat}

theorem reset (e : QueueVeto.FuseTrack.Ready x T) (z : run x T (siteAt T)=true) :
    ∀t,¬trip (QueueVeto.FuseTrack.altered x T) t := by
  intro t
  rw [trip,QueueVeto.FuseTrack.veto e z,QueueVeto.FuseTrack.veto e z,QueueVeto.FuseTrack.veto e z]
  exact QueueVeto.FuseTrack.noBeat t

theorem set (e : QueueVeto.FuseTrack.Ready x T) (z : run x T (siteAt T)=false) :
    trip (QueueVeto.FuseTrack.altered x T) (QueueVeto.FuseTrack.date T) ∧ ∀t<QueueVeto.FuseTrack.date T,¬trip (QueueVeto.FuseTrack.altered x T) t := by
  let y := Flare.Copy.flip (run x T) (siteAt T)
  let q := repair x T (siteAt T) y
  have d : run q T=y :=
    (restore (fun i b => by rw [show y i=Flare.Copy.flip (run x T) (siteAt T) i from rfl,
      Flare.Copy.flip,if_neg (by omega)])).1
  have v : QueueVeto.FuseTrack.Ready q T := by
    rw [QueueVeto.FuseTrack.Ready,d]
    constructor
    · intro i h
      rw [show y i=Flare.Copy.flip (run x T) (siteAt T) i from rfl,Flare.Copy.flip,if_neg (by omega)]
      exact e.1 _ h
    intro i h r
    rw [show y i=Flare.Copy.flip (run x T) (siteAt T) i from rfl,Flare.Copy.flip,if_neg (by omega)]
    exact e.2 _ h r
  have p : run q T (siteAt T)=true := by rw [d];simp [y,Flare.Copy.flip,z]
  have f (t : Nat) : QueueVeto.FuseTrack.altered x T t=run q t 0 := by
    rw [QueueVeto.FuseTrack.altered]
    split
    · rw [QueueVeto.FuseTrack.before e (by omega) _ (by decide),
        QueueVeto.FuseTrack.before v (by omega) _ (by decide)]
    change run y (t-T) 0=_
    rw [←d,←run_add,Nat.add_sub_of_le (by omega)]
  have b : QueueVeto.FuseTrack.altered x T=(fun t => run q t 0) := funext f
  rw [b]
  exact (QueueVeto.FuseTrack.report v p).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
