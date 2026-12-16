import Rule30.TrackTerminalIntervals
import Rule30.TrackTerminalCycle
import Rule30.TrackTerminalReader

/-! On the fixed eight-phase universal moving Queue, the listener can
start at any sample, including a sample in the middle of a pop test.
All raw tap replies from the internal end searches are included. -/
namespace Rule30.TrackTerminal
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable {Q w : Word} {H : Prop}

theorem physical (g : Latch.Emitter Q w H) (v : View) (r : Nat) :
    Visible v 8 (Queue.data (Latch.table Q)).length
      ((Queue.code (Latch.table Q)).row (Weave.input w)) r ↔ H :=
  (readout v (Queue.ready (Latch.table Q) (Weave.input w)) g.ongoing r).trans (detects g v r)

theorem repeatedly (g : Latch.Emitter Q w H) (h : H) (v : View) :
    ∃j b : Nat,∀k,∃z : Word,
      Stream v 8 (Queue.data (Latch.table Q)).length
        ((Queue.code (Latch.table Q)).row (Weave.input w)) (j+40*k+41) z ∧
      test v ((z.drop (b+period v*k)).take (width v))=true := by
  obtain ⟨j,b,e⟩ := recurring g h v
  refine ⟨j,b,fun k => ⟨_,?_,(window ..).mpr (e k)⟩⟩
  exact (stream v (Queue.ready (Latch.table Q) (Weave.input w)) g.ongoing _ _).mpr rfl

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem script (v : View) (r : Nat) :
    Visible v 8 (Queue.data Latch.Script.program).length (Latch.Script.board p s) r ↔
      Halts (Two.step p) (Two.stopped p) s :=
  physical (Latch.Script.correct p s) v r

/-- Empty replies with thirteen intervening pop replies, including
all the intermediate empty tests of all internal end searches. -/
theorem flags (r : Nat) :
    (∃k z i,Stream .empty 8 (Queue.data Latch.Script.program).length (Latch.Script.board p s) k z ∧
      r≤i ∧ z[i]?=some true ∧ z[i+14]?=some true) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [←script p s .empty r]
  simp [Visible,window,Report,Hit,gap]

/-- Four high data-tap samples in a 29-sample window. No boundaries
or tags for the taps, pops, searches or commands enter this test. -/
theorem four (r : Nat) :
    (∃k z i,Stream .raw 8 (Queue.data Latch.Script.program).length (Latch.Script.board p s) k z ∧
      r≤i ∧ z[i]?=some true ∧ z[i+1]?=some true ∧ z[i+27]?=some true ∧ z[i+28]?=some true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←script p s .raw r]
  simp [Visible,window,Report,Hit,gap,Nat.add_assoc,and_assoc]

end Rule30.TrackTerminal
