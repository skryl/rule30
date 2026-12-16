import Rule30.FlareTrackBeatReceiver
import Rule30.FlareTrackBeatMarks
import Rule30.FlareTrackBeatRaw

/-! One zero-branch trial meets the entire receiver contract, with no edits after the initial row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Beat
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type} {P u v : Word} {k h j t i : Nat} {a : Alphabet α}
  {c : Controller α} {w : List α}

open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.TrackPort
open Weave.Counter (Program)
open Weave.Counter.Small (symbols)

namespace Trial

def program : Program (Fin 2) := fun i => if i=0 then .decX 0 1 else .halt
def input : Two.Config (Fin 2) := ⟨0,0,0⟩

def alphabet := symbols 2
def controller := Weave.Counter.Small.machine program
def start := Weave.Counter.Small.input input

private theorem height : (symbols 2).h=11 := by
  change Nat.log2 1874+1=11
  have a : 10≤(1874:Nat).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have b : (1874:Nat).log2<11 := (Nat.log2_lt (by decide)).mpr (by decide)
  omega

private theorem width : alphabet.B=4096 := by
  rw [Alphabet.B,alphabet,height]

private theorem origin : Weave.Counter.level input=0 := Nat.log2_zero

set_option maxRecDepth 4000 in
theorem sent (b : t≤362) : sends program input t ↔ dates t := by
  have safe := (Weave.Counter.Small.correct program input).1
  have ne := Weave.Counter.Small.nonempty program
  have r : alphabet.Represents controller start (Binary.word program input) :=
    alphabet.represents controller (Weave.Counter.Small.present input)
  obtain ⟨l,r1⟩ := atStride alphabet controller ne (k:=13)
    (safe 0 (alphabet.active controller r)) r
      (by rw [width,Weave.Counter.Small.input,Weave.Counter.compact,origin];decide +kernel)
      (by rw [width,Weave.Counter.Small.input,Weave.Counter.compact,origin];decide +kernel)
  have z1 := r1 (by rw [Weave.Counter.Small.input,Weave.Counter.compact,origin];decide +kernel)
  obtain ⟨g,r2⟩ := atStride alphabet controller ne (k:=14)
    (safe 1 (alphabet.active controller z1)) z1
      (by rw [width,Weave.Counter.Small.input,Weave.Counter.compact,origin];decide +kernel)
      (by rw [width,Weave.Counter.Small.input,Weave.Counter.compact,origin];decide +kernel)
  have z2 := r2 (by rw [Weave.Counter.Small.input,Weave.Counter.compact,origin];decide +kernel)
  obtain ⟨f,_⟩ := atStride alphabet controller ne (k:=11)
    (safe 2 (alphabet.active controller z2)) z2
      (by rw [width,Weave.Counter.Small.input,Weave.Counter.compact,origin];decide +kernel)
      (by rw [width,Weave.Counter.Small.input,Weave.Counter.compact,origin];decide +kernel)
  rw [sends,height]
  change marks 11 (alphabet.program controller) (Binary.word program input) t ↔ dates t
  exact three (alphabet.program controller) (u:=Binary.word program input) l g f b

theorem supplied (m : Nat) : supplies (board m seed) m (sends program input) := by
  refine ⟨init _ _,fun t h => ?_⟩
  have c : packet (board m seed) m 362 :=
    (actual m (by decide)).mpr (.inr (.inr rfl))
  have e : t≤362 := by
    apply Nat.le_of_not_lt
    intro g
    exact Bool.false_ne_true (c.bits.1.symm.trans ((h 362 g).2 (by decide)))
  refine ⟨fun a => (actual m e).mpr ((sent e).mp a),fun a => ?_⟩
  have f := mt (sent e).mpr a
  unfold dates at f
  exact clean _ (by omega)

theorem physical (m : Nat) :
    (Column.detects (board m seed) ↔ Halts (Two.step program) (Two.stopped program) input) ∧
    (Column.detects (board m seed) ↔
      Halts CTS.next CTS.halted (CTS.initial (Binary.source program) (Binary.input program input))) ∧
    Column.Heartbeat.breaks (board m seed) (545+286*m) :=
  ⟨detector program input (supplied m),detectorTag program input (supplied m),(caughtAt m).2⟩

end Trial

end Rule30.DoubleRelay.Bobbin.Track.Beat
