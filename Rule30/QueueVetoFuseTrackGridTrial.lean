import Rule30.QueueVetoFuseTrackGridWord

/-! Prescribe the second potential warning by a closed formula.
The command index only uses length. The elapsed count additionally
uses a distinguished input letter and the encoded initial age. -/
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

def letter (w : Word) := w[2*(w.length/5)]?.getD false
def initialAge (w : Word) := age 0 (Weave.input w)
def elapsed (w : Word) :=
  2^rank w*(2053+8830588026886*(letter w).toNat)-initialAge w
def board (w : Word) : Trial := ⟨P,w,rank w,elapsed w⟩

variable {w : Word} {m : Nat} {b : Bool}

theorem value (g : Good m b w) : letter w=b := by
  have z := g.2 ⟨2,by decide⟩
  change w[2^m*2]?=some b at z
  rw [letter,g.1,show 2*(2^m*5/5)=2^m*2 by omega,z]
  rfl

theorem full (g : Good m b w) :
    Queue.Binary.elapsed (table P) (Weave.input w) (rank w)=elapsed w := by
  change age (rank w) (atRank P w (rank w)).tape-initialAge w=_
  rw [age,(second g).2.2,elapsed,value g]
  cases b <;> rfl

theorem authentic (g : Good m b w) : (board w).Genuine :=
  (board w).certified.mpr ⟨fun i l => persists g i
    (Nat.lt_succ_of_lt (show i<rank w from l)),(full g).symm⟩

theorem late (g : Good m b w) : 10≤(board w).j := by
  have := limit g;change 10≤rank w;omega

theorem head (g : Good m b w) : (board w).tape.headD true=(!b) := by
  have h : (board w).tape.head?=some (!b) := (second g).2.1
  cases e : (board w).tape with
  | nil => rw [e] at h;contradiction
  | cons i u => rw [e,List.head?_cons] at h;exact Option.some.inj h

theorem read (g : Good m b w) :
    run (board w).seed (board w).ticks (board w).site=(!b) :=
  ((board w).contact _ ((board w).state (authentic g))).trans (head g)

theorem physical (g : Good m b w) :
    FuseLine.First (board w).seed 0 (date (board w).ticks) ↔ b=false := by
  constructor
  · intro h
    have p := ((board w).signal (late g) (authentic g)).mp ⟨_,h.1⟩
    rwa [head g,Bool.not_eq_true'] at p
  intro e
  exact ((board w).arrival (late g) (authentic g) (by rw [head g,e];rfl)).1

theorem exact (g : Good m b w) :
    (∃ t,FuseLine.pulse ((code board).row w) 0 t) ↔
      Weave.Stops (machine P).compile (false,w) := by
  rw [encoded,selected g]
  change (board w).Heard ↔ _
  rw [(board w).signal (late g) (authentic g),head g,Bool.not_eq_true']

theorem quiet (g : Good m true w) (t : Nat) : ¬FuseLine.pulse (board w).seed 0 t :=
  fun h => (board w).quiet (late g) (authentic g) (head g) ⟨t,h⟩

theorem disabled (g : Good m false w) (t : Nat) :
    altered (board w).seed (board w).ticks t=beat t :=
  veto ((board w).gap (late g) _ ((board w).state (authentic g))) (read g) t

end Grid
end Rule30.QueueVeto.FuseTrack
