import Rule30.QueueDialTempoBalance

/-! The trial is the actual launch of a uniquely parsed command, has a unique physical move, and reads an endogenous voltage within its physical wait. -/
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


variable {m : Nat} {a b : Bool} {w : Word}

def voltage (w : Word) := run (board w).seed (board w).ticks (board w).site
def launch (w : Word) := (board w).clock.row (board w).u
def ray (w : Word) := (board w).clock.tap (Duplex.rank w+1)
def hold (w : Word) := (board w).clock.P*2^Duplex.rank w

theorem parsedAt (g : Good m a b w) (k : Nat) (v : Word) :
    probe (board w).clock (raw (program Duplex.P)).length (launch w) k v=true ↔
    Duplex.rank w=k ∧ v=(atRank Duplex.P w (Duplex.rank w)).tape := by
  rw [launch,authentic g]
  exact reading rfl (current g) k v

theorem actionAt (g : Good m a b w) :
    ∃s,2^Duplex.rank w≤s ∧
      (∀d,Advances (board w).clock (shape (program Duplex.P)) (launch w) d ↔ d=s) ∧
      (board w).u+s=timing (program Duplex.P) (input w) (Duplex.rank w+1) := by
  rw [launch,authentic g]
  exact move (board w).loaded rfl (Duplex.moving g)

theorem ready (g : Good m a b w) : QueueVeto.FuseTrack.Ready (board w).seed (board w).ticks := by
  obtain ⟨v,d,_⟩ := represents (Duplex.rank w) (atRank Duplex.P w (Duplex.rank w)).tape
  exact (board w).gap (by change 10≤Duplex.rank w;unfold Duplex.rank;omega) v ((scheduled g).trans d)

theorem relay (w : Word) : frame (launch w) (hold w) (ray w)=voltage w :=
  (board w).rawTap

theorem sourceValue (g : Good m a b w) :
    voltage w=(atRank Duplex.P w (Duplex.rank w)).tape.headD true := by
  obtain ⟨v,d,y⟩ := represents (Duplex.rank w) (atRank Duplex.P w (Duplex.rank w)).tape
  exact ((board w).contact v ((scheduled g).trans d)).trans y

theorem value (g : Good m a b w) : voltage w=(a^^b) := by
  rw [sourceValue g]
  obtain ⟨v,h⟩ := List.head?_eq_some_iff.mp (Duplex.vote g)
  rw [h];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
