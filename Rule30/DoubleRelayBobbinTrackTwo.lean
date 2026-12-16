import Rule30.DoubleRelayBobbinTrackCompiler
import Rule30.DoubleRelayBobbinWeaveCounterSymbols
import Rule30.DoubleRelayBobbinWeaveCounterSmallRun
import Rule30.DoubleRelayBobbinWeaveQueue

/-! All finite two-counter programs reduce to ordinary cyclic tag
with eight phases. The appendants depend on the instruction table
only. An independent moving observer theorem runs the same program
on the previously verified Rule 30 queue. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {Q : Type} {n : Nat}

theorem counter (a : Alphabet (Weave.Counter.Cell Q)) (p : Q → Two.Instr Q)
    (s : Two.Config Q) :
    Weave.Stops (machine (a.program (Weave.Counter.controller p))).compile
      (false,a.input (Weave.Counter.controller p) (Weave.Counter.compact s)) ↔
        Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Weave.Counter.compact_correct p s
  exact (a.correct _ (Weave.Counter.nonempty p) (Weave.Counter.present _ _) safe).trans h

namespace Binary
open Weave.Counter (Program)

def payload (p : Program (Fin n)) : Word :=
  (Weave.Counter.Small.symbols n).program (Weave.Counter.Small.machine p)

def source (p : Program (Fin n)) : CTS.Program := Weave.program (machine (payload p)).compile

def word (p : Program (Fin n)) (s : Two.Config (Fin n)) :=
  (Weave.Counter.Small.symbols n).input (Weave.Counter.Small.machine p)
    (Weave.Counter.Small.input s)

def input (p : Program (Fin n)) (s : Two.Config (Fin n)) := Weave.input (word p s)

theorem compiled (p : Program (Fin n)) (s : Two.Config (Fin n)) :
    Weave.Stops (machine (payload p)).compile (false,word p s) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Weave.Counter.Small.correct p s
  exact ((Weave.Counter.Small.symbols n).correct _ (Weave.Counter.Small.nonempty p)
    (Weave.Counter.Small.present s) safe).trans h

theorem eight (p : Program (Fin n)) : (source p).size=8 := rfl

theorem correct (p : Program (Fin n)) (s : Two.Config (Fin n)) :
    Halts CTS.next CTS.halted (CTS.initial (source p) (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  compiled p s

def row (p : Program (Fin n)) (s : Two.Config (Fin n)) :=
  Weave.QueueRun.seed (machine (payload p)) (word p s)

def report (p : Program (Fin n)) := Weave.QueueRun.report (machine (payload p))

theorem moving (p : Program (Fin n)) (s : Two.Config (Fin n)) :
    report p (row p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (Weave.QueueRun.decoded _ _).trans (compiled p s)

end Binary
end Rule30.DoubleRelay.Bobbin.Track
