import Rule30.TrackSpoolDuoCounter

/-! Two complete track commands of the same compiled eight-rule
program, for every universal interpreter input. The equivalence
for unbounded halting is a separate claim about the source. -/
namespace Rule30.TrackSpool.Duo.Fixed
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def tape (x : Nat) := Machine.tape Universal.program (Track.Fixed.start x)
def signal (x : Nat) := Machine.pin Universal.program (Track.Fixed.start x)

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem commands :
    let x := Universal.number p s
    let u := Switch.Universal.word x
    let y := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    let k := cost Track.Fixed.P u
    let d := cost Track.Fixed.P (tape x 1)
    tape x 0=u ∧
    iterateSource CTS.next y k=Switch.source Track.Fixed.P (tape x 1) ∧
    iterateSource CTS.next y (k+d)=Switch.source Track.Fixed.P (tape x 2) :=
  Machine.two Universal.program (Universal.initial p s) (Universal.active p s)

theorem pin :
    let x := Universal.number p s
    signal x=decide (Weave.Counter.chosen (Weave.Counter.order Universal.program Universal.entry)
      (Track.Fixed.start x)=0) :=
  Machine.zero Universal.program (Universal.initial p s) (Universal.active p s)

theorem source :
    Halts CTS.next CTS.halted (CTS.initial Track.Fixed.source (Track.Fixed.input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Track.Fixed.correct p s

end Rule30.TrackSpool.Duo.Fixed
