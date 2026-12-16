import Rule30.DoubleRelayBobbinTrackPostLanding

/-! Three continuations of the selected physical Track command.
The western preparations differ. The source input cells, earlier
commands and the selected ray are literally the same. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Landing
open TrackLanding (Slot site date)
open TrackUniform (row)
open TrackTriplet (stream)
open TrackChime.Courier
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def receiver (P w : Word) (i : Nat) (a : Slot) :=
  installed (prepare 391 (hops P w i a) Sink.west) P w i a
def train (P w : Word) (i : Nat) (a : Slot) :=
  installed (program (hops P w i a)) P w i a

variable {P w : Word} {H : Prop} (i : Nat) (a : Slot) (h : Latch.Emitter P w H)
include h

local notation "T" => date P w i a
local notation "K" => hops P w i a
local notation "A" => site P w i a
local notation "B" => stream P w i

theorem infinite (n l : Nat) :
    let x := installed (control n) P w i a
    Port (HiddenTile.Fir.view (run x (T+period n*l)) (A-4-↑l)) (control n) B ∧
    run x (T+period n*l) (A-↑l)=B ∧
    run (Quiet.Beam.veto x T A) (period n*l) (A-↑l)= !B := by
  have q := Post.line (row P w) T K n l
  dsimp only at q
  rw [raw i a h,placed i a h,show (160:Int)+↑K=A-4 by
    have e := placed i a h;unfold here at e;omega] at q
  exact q

theorem detection :
    let x := receiver P w i a
    (repeats Sink.alarm x ↔ B=true) ∧
    ((∃s,Sink.alarm x (T+s)) ↔ B=true) ∧
    (repeats Sink.alarm (Quiet.Beam.veto x T A) ↔ B=false) := by
  have q := verdict (row P w) T K
  dsimp only at q
  rw [raw i a h,placed i a h] at q
  exact q

theorem crossed :
    let x := receiver P w i a
    run x (T+73400320*K) 164=B ∧
    run (Quiet.Beam.veto x T A) (73400320*K) 164= !B := by
  have q := onward (row P w) T K
  dsimp only at q
  rw [raw i a h,placed i a h] at q
  exact q

theorem first :
    let x := train P w i a
    let z := Quiet.Beam.veto x T A
    run x (T+73400320*K) 164=B ∧
    run z (73400320*K) 164= !B ∧
    TrioStart.events (run x T) K 0=B ∧ TrioStart.events z K 0= !B ∧
    TrioStart.state (run x T) K 0=(if B then 1 else 0) ∧
    TrioStart.state z K 0=(if B then 0 else 1) := by
  have q := transfer (row P w) T K
  have g := loaded (row P w) T K
  dsimp only [reverse] at q g
  rw [raw i a h,placed i a h] at q g
  exact ⟨q.1,q.2.1,q.2.2.1,q.2.2.2,g⟩

theorem joined :
    let x := train P w i a
    let q := TrioStart.fired (run x T) K
    let z := Quiet.Beam.veto x T A
    (repeats TrioStart.alarm x ↔ q) ∧ ((∃s,TrioStart.alarm x (T+s)) ↔ q) ∧
      (repeats TrioStart.alarm z ↔ TrioStart.fired z K) := by
  have f := latch (row P w) T K
  dsimp only [reverse] at f
  rw [placed i a h] at f
  exact f

end Rule30.DoubleRelay.Bobbin.Track.Post.Landing
