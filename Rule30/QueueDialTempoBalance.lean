import Rule30.QueueDialTempoRun

/-! Two independent additions suffice to place the one physical trial at an exact command launch for all four cases. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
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
open Duplex (Good P block rank)

private theorem prefixAt (a : Bool) :
    let k := if a then 3 else 7
    let n := if a then 1048 else 1240
    let w := if a then [false,true,false,false,true,false,true,false,false,true] else
      [false,false,false,true,true,false]
    (machine Duplex.P).state (false,Duplex.block a a) k=(false,w) ∧
    Weave.clock (machine Duplex.P).compile (false,Duplex.block a a) k=n := by
  cases a <;> decide +kernel

set_option maxHeartbeats 2200000 in
private theorem lowAt (a : Bool) : Binary.body (atRank Duplex.P (Duplex.block a a) 1246).tape=(if a then 4415361123331 else 18032008010138627) := by
  have y := prefixAt a
  have t := (machine Duplex.P).reached (false,Duplex.block a a) (if a then 3 else 7)
  rw [y.1,y.2] at t
  change Binary.body (iterateSource CTS.next (Weave.start (machine Duplex.P).compile (false,Duplex.block a a)) 1246).tape=(if a then 4415361123331 else 18032008010138627)
  rw [show (1246:Nat)=(if a then 1048 else 1240)+(if a then 198 else 6) by cases a <;> decide,
    Code.plus,t]
  cases a <;> decide +kernel

variable {m : Nat} {a b : Bool} {w : Word}


def spacing := 18027592649015298
def scale (w : Word) :=
  18045254093506579+spacing*(!Duplex.first w).toNat+spacing*(!Duplex.second w).toNat
def board (w : Word) : QueueVeto.FuseTrack.Trial :=
  ⟨Duplex.P,w,Duplex.rank w,2^Duplex.rank w*scale w-Duplex.epoch w⟩

theorem balance (g : Good m a b w) :
    stamp (Duplex.rank w) (atRank Duplex.P w (Duplex.rank w)).tape=2^Duplex.rank w*scale w := by
  have l : Duplex.rank w≠0 := by unfold Duplex.rank;omega
  rw [stamp,scale,(Duplex.inputs g).1,(Duplex.inputs g).2]
  congr 1
  unfold charge extra
  rw [if_neg l]
  by_cases e : a=b
  · subst b
    rw [←Duplex.below g,Duplex.lower g,lowAt]
    cases a <;> decide
  have d : b=(!a) := Bool.eq_not_of_ne (Ne.symm e)
  subst b
  rw [(Duplex.positiveVote g).2,Track.Timing.ten_body]
  cases a <;> decide

theorem current (g : Good m a b w) :
    live (program Duplex.P) (input w) (Duplex.rank w) := fun i l => Duplex.moving g i (by omega)

theorem authentic (g : Good m a b w) :
    (board w).u=timing (program Duplex.P) (input w) (Duplex.rank w) := by
  have f : Duplex.epoch w+timing (program Duplex.P) (input w) (Duplex.rank w)=
      stamp (Duplex.rank w) (atRank Duplex.P w (Duplex.rank w)).tape :=
    reaches (c:=(board w).clock) rfl (current g)
  change 2^Duplex.rank w*scale w-Duplex.epoch w=_
  rw [←balance g,←f,Nat.add_sub_cancel_left]

theorem scheduled (g : Good m a b w) :
    (board w).epoch+(board w).u=stamp (Duplex.rank w) (atRank Duplex.P w (Duplex.rank w)).tape := by
  rw [authentic g]
  exact reaches (c:=(board w).clock) rfl (current g)

theorem separation (g : Good m a b w) :
    (board w).epoch+(board w).lag=
    2^Duplex.rank w*(18045254093506580+spacing*(!a).toNat+spacing*(!b).toNat) := by
  rw [Trial.lag,←Nat.add_assoc,scheduled g,balance g,scale,(Duplex.inputs g).1,(Duplex.inputs g).2,
    show (board w).j=Duplex.rank w from rfl]
  rw [←Nat.mul_succ];congr 1;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
