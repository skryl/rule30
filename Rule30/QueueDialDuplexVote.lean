import Rule30.QueueDialDuplexGrid

/-! A second warning after two genuine generated writes. The two recurrent branches present low heads with longer tails at that same rank. -/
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


def Low (v : Word) := 12≤v.length ∧ v.head?=some false

private theorem last (a : Bool) :
    (atRank P (block a (!a)) 1246).tape=ten := by
  have z := cleared a
  unfold atRank at z ⊢
  rw [show (1246:Nat)=1216+30 from rfl,Code.plus,z]
  exact congrArg CTS.Config.tape (Track.Timing.last10 P positive 1 (by decide))

private theorem prefixAt (a : Bool) :
    let k := if a then 3 else 7
    let n := if a then 1048 else 1240
    let w := if a then [false,true,false,false,true,false,true,false,false,true] else
      [false,false,false,true,true,false]
    (machine P).state (false,block a a) k=(false,w) ∧
    Weave.clock (machine P).compile (false,block a a) k=n := by
  cases a <;> decide +kernel

set_option maxHeartbeats 2200000 in
private theorem lowAt (a : Bool) : Low (atRank P (block a a) 1246).tape := by
  have y := prefixAt a
  have t := (machine P).reached (false,block a a) (if a then 3 else 7)
  rw [y.1,y.2] at t
  change Low (iterateSource CTS.next (Weave.start (machine P).compile (false,block a a)) 1246).tape
  rw [show (1246:Nat)=(if a then 1048 else 1240)+(if a then 198 else 6) by cases a <;> decide,
    Code.plus,t]
  unfold Low
  cases a <;> decide +kernel

variable {m : Nat} {a b : Bool} {w : Word}

theorem positiveVote (g : Good m a (!a) w) :
    atRank P w (rank w-20)=warning P ∧ (atRank P w (rank w)).tape=ten := by
  rw [←below g,show base w+1246-20=base w+1226 by omega,lower g,lower g]
  exact ⟨warningAt a,last a⟩

theorem negativeVote (g : Good m a a w) : Low (atRank P w (rank w)).tape := by
  rw [←below g,lower g]
  exact lowAt a

theorem ending (g : Good m a (!a) w) : Track.Ends (Track.boundary P w) (rank w+10) := by
  have y := (Track.warn_ends positive).earlier
    (x:=Track.boundary P w) (j:=rank w-20) (positiveVote g).1 (by decide)
  rwa [show rank w-20+30=rank w+10 by unfold rank;omega] at y

theorem repeats (g : Good m a a w) : ¬Weave.Stops (machine P).compile (false,w) := by
  rw [Track.shifted _ _ m,compressed g]
  exact running a

theorem stops (g : Good m a b w) : Weave.Stops (machine P).compile (false,w) ↔ a≠b := by
  by_cases e : a=b
  · subst b;exact iff_of_false (repeats g) (by simp)
  have d : b=(!a) := Bool.eq_not_of_ne (Ne.symm e)
  subst b
  exact iff_of_true (ending g).terminal e

theorem vote (g : Good m a b w) :
    (atRank P w (rank w)).tape.head?=some (a^^b) := by
  by_cases e : a=b
  · subst b;rw [Bool.xor_self];exact (negativeVote g).2
  have d : b=(!a) := Bool.eq_not_of_ne (Ne.symm e)
  subst b
  rw [(positiveVote g).2]
  cases a <;> rfl

theorem moving (g : Good m a b w) : live (program P) (input w) (rank w+1) := by
  intro i l e
  have y : (atRank P w i).tape=[] := e
  have z := Track.Timing.sticky y (rank w-i)
  rw [atRank,←Code.plus,Nat.add_sub_of_le (by omega : i≤rank w)] at z
  have f := vote g
  rw [atRank,z] at f;contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Duplex
