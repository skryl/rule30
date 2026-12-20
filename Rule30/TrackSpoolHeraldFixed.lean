import Rule30.TrackSpoolHeraldCorrect

/-! The exact universal eight-rule program. Only the input changes,
by a constant prefix. Its monitor has four states, one of them a
permanent positive answer. A physical Rule 30 alarm for this same
unbounded source is a separate problem. -/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
open Weave.Counter.Small (symbols)
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Fixed

def word (x : Nat) := Track.Fixed.P ++ Switch.Universal.word x
def tape (x : Nat) := Weave.input (word x)
def seed (x : Nat) := CTS.initial Track.Fixed.source (tape x)

theorem prefixWord (x : Nat) :
    tape x=Weave.input Track.Fixed.P ++ Track.Fixed.tape x := by
  rw [tape,word,Weave.input,List.flatMap_append];rfl

theorem marked (x : Nat) :
    Rings clear (seed x) ↔ Halts (Two.step Universal.program) (Two.stopped Universal.program)
      (Track.Fixed.start x) := by
  let s := Track.Fixed.start x
  let c := Weave.Counter.Small.machine Universal.program
  let a := symbols Universal.size
  have f : Frames a c (Weave.Counter.Small.input s) (word x) :=
    load a c (Weave.Counter.Small.present s)
  obtain ⟨safe,g⟩ := Weave.Counter.Small.correct Universal.program s
  exact (detects a c (Weave.Counter.Small.nonempty _) safe f (s:=clear) (by decide)).trans g

theorem exactHalt (x : Nat) :
    Rings clear (seed x) ↔ Halts CTS.next CTS.halted (seed x) := by
  let s := Track.Fixed.start x
  let c := Weave.Counter.Small.machine Universal.program
  let a := symbols Universal.size
  have f : Frames a c (Weave.Counter.Small.input s) (word x) :=
    load a c (Weave.Counter.Small.present s)
  exact iff_empty a c (Weave.Counter.Small.nonempty _)
    (Weave.Counter.Small.correct Universal.program s).1 f (s:=clear) (by decide)

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem universal :
    (∃n,watch clear (seed (Universal.number p s)) n=hit) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (marked _).trans (Universal.fixed p s)

theorem compiled :
    Halts CTS.next CTS.halted (seed (Universal.number p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (exactHalt _).symm.trans (universal p s)

theorem finite (i : Nat) (l : i≤Switch.limit (word (Universal.number p s)).length) :
    let u := word (Universal.number p s)
    Switch.observe Track.Fixed.P
      (run (Switch.seed Track.Fixed.P 0 u) (Switch.clock Track.Fixed.P u.length i)) 0 u.length i=
      iterateSource CTS.next (seed (Universal.number p s))
        (Code.elapsed (seed (Universal.number p s)) i) :=
  Switch.Universal.literal _ _ l

end Fixed

end Rule30.TrackSpool.Herald
