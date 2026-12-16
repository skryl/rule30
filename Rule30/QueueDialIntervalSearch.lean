import Rule30.QueueDialHeraldResult
import Rule30.TrackGatherResult

/-! Two bisections find a phase with the successive values 110 at any positive rank, even for a highly oscillatory waveform. -/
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

def wave (q : Clock) (k t : Nat) := q.row t (q.tap (k+1))
def parity (t : Nat) := decide (t%2=1)
def change (q : Clock) (k t : Nat) := wave q k t ^^ parity t

theorem twin (q : Clock) (k t : Nat) :
    wave q k (t+2^(k+1))=(!wave q k t) := Bool.eq_not_of_ne (q.front t (k+1)).1

theorem edge (q : Clock) (k t : Nat) :
    change q k (t+2^(k+1))=(!change q k t) := by
  have y : (t+2^(k+1))%2=t%2 := by rw [Nat.pow_succ];omega
  rw [change,change,twin,parity,parity,y];simp

variable (q : Clock) (k : Nat)
def first := if change q k 0 then 2^(k+1) else 0
def mid := bisect (change q k) (k+1) (first q k)
def flat := if wave q k (mid q k) then mid q k else mid q k+2^(k+1)
def missing (i : Nat) := !(wave q k i && wave q k (i+1))
def startAt := bisect (missing q k) (k+1) (flat q k)

theorem joined : wave q k (mid q k)=wave q k (mid q k+1) := by
  have e : change q k (first q k)=false := by
    rw [first];split
    · rw [←Nat.zero_add (2^(k+1)),edge];simp_all
    simp_all
  have f := (finds (change q k) (k+1) (first q k) e (by rw [edge,e];rfl)).2.2
  change change q k (mid q k)=false ∧ change q k (mid q k+1)=true at f
  have g : parity (mid q k+1)=(!parity (mid q k)) := by
    unfold parity
    by_cases a : mid q k%2=1
    · rw [decide_eq_true a,decide_eq_false (by omega : (mid q k+1)%2≠1)];rfl
    rw [decide_eq_false a,decide_eq_true (by omega : (mid q k+1)%2=1)];rfl
  rw [change,change,g] at f
  cases x : wave q k (mid q k) <;> cases y : wave q k (mid q k+1) <;>
    rw [x,y] at f <;> simp_all

theorem together : wave q k (flat q k)=true ∧ wave q k (flat q k+1)=true := by
  rw [flat]
  split
  · rw [←joined];simp_all
  rw [show mid q k+2^(k+1)+1=mid q k+1+2^(k+1) by omega,twin,twin,←joined]
  simp_all

theorem found : wave q k (startAt q k)=true ∧ wave q k (startAt q k+1)=true ∧
    wave q k (startAt q k+2)=false := by
  obtain ⟨a,b⟩ := together q k
  have l : missing q k (flat q k)=false := by rw [missing,a,b];rfl
  have h : missing q k (flat q k+2^(k+1))=true := by rw [missing,twin,a];rfl
  have u := (finds (missing q k) (k+1) (flat q k) l h).2.2
  change missing q k (startAt q k)=false ∧ missing q k (startAt q k+1)=true at u
  simp [missing] at u
  exact ⟨u.1.1,u.1.2,u.2.resolve_left (by rw [u.1.2];decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
