import Rule30.QueueVetoFuseTrackCode

/-! Two independently variable bits choose between a shared drain and two distinct recurrent Track states. The source program is fixed. -/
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


def P : Word := [false,false,true,true,false]
def block (a b : Bool) : Word :=
  [false,false,true,false,false,false,true,false,false,false,a,false,false,false,b,false,false]
def cycle (b : Bool) : Word := if b then P else [false,false,true]

theorem positive : 0<P.length := by decide

theorem drain (a : Bool) :
    (machine P).state (false,block a (!a)) 6=(false,[false]) ∧
    Weave.clock (machine P).compile (false,block a (!a)) 6=1216 := by
  cases a <;> decide +kernel

theorem returns (a : Bool) :
    (machine P).state (false,block a a) (4)=(false,cycle a) ∧
    (machine P).state (false,cycle a) (if a then 2 else 4)=(false,cycle a) := by
  cases a <;> decide +kernel

theorem running (a : Bool) : ¬Weave.Stops (machine P).compile (false,block a a) := by
  rw [Track.shifted _ _ (4),(returns a).1,Weave.Machine.terminal]
  rintro ⟨n,e⟩
  let k := if a then 2 else 4
  have q (j : Nat) : (machine P).state (false,cycle a) (j*k)=(false,cycle a) := by
    induction j with
    | zero => rw [Nat.zero_mul];rfl
    | succ j ih => rw [Nat.succ_mul,Weave.Machine.advance,ih];exact (returns a).2
  apply Track.prior (machine P) (false,cycle a) (n*k) _ n
      (Nat.le_mul_of_pos_right _ (by unfold k;split <;> decide)) e
  rw [q]
  cases a <;> decide

theorem cleared (a : Bool) :
    atRank P (block a (!a)) 1216=Track.boundary P [false] := by
  obtain ⟨y,z⟩ := drain a
  change iterateSource CTS.next (Track.boundary P (block a (!a))) 1216=_
  rw [←z,Track.boundary,Weave.Machine.reached,y]
  rfl

theorem warningAt (a : Bool) :
    atRank P (block a (!a)) 1226=warning P := by
  have z := cleared a
  unfold atRank at z ⊢
  rw [show (1226:Nat)=1216+10 from rfl,Code.plus,z]
  exact Track.Timing.last30 P positive 1 (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
