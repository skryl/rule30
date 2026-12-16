import Rule30.QueueDialSparkClock

/-! The tuned tap alternates each ordinary tick through the full label width. The same train returns at every half-turn, with opposite polarity. -/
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

theorem clear {t : Nat} (j : Int) (p : a.tune.lead<j) (e : j+2*↑t<0) :
    frame a.board.x t j=false := by
  have z : Center.Edge a.ref.x 0 := (Factor.train a.rail).start
  have f : frame a.board.x t j=frame (fun _ => false) t j :=
    light_cone (fun i l g => (a.done.east i (by omega)).trans (z.2 _ (by omega)))
  have w (t : Nat) : run (fun _ => false) t=(fun _ => false) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  rw [f,frame,w]

private theorem stepAt (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i = (frame x t i ^^ (frame x t (i+1) || frame x t (i+2))) := by
  rw [Ruler.add]
  generalize frame x t=y
  rw [frame,run,run,Rule30.step,localRule,Int.natCast_one,show i+1-1=i by omega,show i+1+1=i+2 by omega]

theorem high (t : Nat) (l : 2*t+2≤a.k) :
    frame a.board.x t a.tune.lead=true := by
  induction t with
  | zero => rw [Ruler.origin];exact a.done.on
  | succ t ih =>
    have g := a.done.right
    have d := a.bound
    unfold index at d
    rw [stepAt,ih (by omega),a.clear _ (by omega) (by omega),a.clear _ (by omega) (by omega)]
    rfl

theorem beat (t : Nat) (l : 2*t+2≤a.k) :
    frame a.board.x t (a.board.tap a.index)=decide (t%2=1) := by
  rw [a.rank]
  induction t with
  | zero => rw [Ruler.origin];exact a.done.off
  | succ t ih =>
    have d := a.done.left
    have e := a.done.gap
    have g := a.done.right
    have y : (frame a.board.x t (a.tune.pin+1) || frame a.board.x t (a.tune.pin+2))=true := by
      rcases (show a.tune.pin+1=a.tune.lead ∨ a.tune.pin+2=a.tune.lead by omega) with z|z
      · rw [z,a.high _ (by omega)];rfl
      rw [z,a.high _ (by omega),Bool.or_true]
    rw [stepAt,y,ih (by omega),Bool.xor_true]
    by_cases z : t%2=1
    · rw [decide_eq_true z,decide_eq_false (by omega : (t+1)%2≠1)];rfl
    rw [decide_eq_false z,decide_eq_true (by omega : (t+1)%2=1)];rfl

theorem train (t m : Nat) (l : 2*t+2≤a.k) :
    frame a.board.x (a.half*m+t) (a.board.tap a.index)=
      (decide (t%2=1) ^^ decide (m%2=1)) := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.zero_add,a.beat _ l];simp
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (a.half*m),Nat.add_assoc]
    change frame a.board.x (a.board.P*2^a.index+_) _=_
    rw [Click.opposite,ih]
    by_cases z : m%2=1
    · rw [decide_eq_true z,decide_eq_false (by omega : (m+1)%2≠1)];simp
    rw [decide_eq_false z,decide_eq_true (by omega : (m+1)%2=1)];simp

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
