import Rule30.QueueVetoFuseTrackGridTrial
import Rule30.QueueVetoFuseTrackEarlier

/-! Two true command probes on the same orbit. Twenty commands
before the contact, even the immortal comparison has a real high.
Both runs stay on the same stationary beat through that probe. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Grid
open Track (machine thin)
open Track.Timing (ten sticky)
open Queue.Flare.Focus.Path (live)

def prior (w : Word) := rank w-20
def former (w : Word) := Queue.Binary.elapsed (table P) (Weave.input w) (prior w)
def early (w : Word) := (board w).probeTick (prior w) (former w)
def point (w : Word) := (board w).probeSite (prior w) (former w)

variable {w : Word} {m : Nat} {b : Bool}

theorem later (g : Good m b w) :
    (Weave.input w).length≤prior w ∧ prior w+20=(board w).j := by
  have := limit g
  change (Weave.input w).length≤prior w ∧ prior w+20=rank w
  rw [Weave.length];unfold prior;omega

theorem routed (g : Good m b w) :
    Route P (board w).clock (prior w) (former w) := by
  have l := (later g).2
  change prior w+20=rank w at l
  exact (route (board w).loaded
    (show (board w).clock.E=age 0 (Weave.input w) from rfl) _ _).mpr
    ⟨fun i v => persists g i (by omega),rfl⟩

theorem trueHigh (g : Good m b w) :
    run (board w).seed (early w) (point w)=true := by
  have l := (later g).2
  have q := (board w).authentic (j:=prior w) (by omega) (routed g)
  have z : (atRank (board w).P (board w).w (prior w)).tape.head?=some true :=
    (first g).2.1
  cases e : (atRank (board w).P (board w).w (prior w)).tape with
  | nil => rw [e] at z;contradiction
  | cons h t =>
    rw [e,List.head?_cons] at z
    rw [e,List.headD_cons,Option.some.inj z] at q
    exact q

theorem sooner (g : Good m b w) : early w<(board w).ticks :=
  (board w).sooner (authentic g) (j:=prior w) (by have := (later g).2;omega) (routed g)

theorem missed (g : Good m b w) (t : Nat) (l : t≤(board w).ticks) :
    run (board w).seed t 0=beat t := by
  have d := (board w).gap (late g) _ ((board w).state (authentic g))
  rw [before d l _ (by decide),Int.add_zero];rfl

theorem pair (g : Good m b w) :
    run (board w).seed (early w) (point w)=true ∧
    early w<(board w).ticks ∧
    (∀ t≤early w,run (board w).seed t 0=beat t) ∧
    run (board w).seed (board w).ticks (board w).site=(!b) ∧
    ((board w).Heard ↔ Weave.Stops (machine P).compile (false,w)) := by
  have e := exact g
  rw [encoded] at e
  exact ⟨trueHigh g,sooner g,fun t l => missed g t (Nat.le_trans l (Nat.le_of_lt (sooner g))),
    read g,e⟩

end Grid
end Rule30.QueueVeto.FuseTrack
