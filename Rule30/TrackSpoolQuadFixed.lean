import Rule30.TrackSpoolQuadRun
import Rule30.TrackSpoolSwitchFixed

/-! Specialization to the fixed universal source. The finite
Rule 30 readout bound is separate from the source halt theorem. -/
namespace Rule30.TrackSpool.Quad.Universal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000

def row (x : Nat) := seed Track.Fixed.P 0 (Switch.Universal.word x)
def tape (x i : Nat) :=
  let n := (Switch.Universal.word x).length
  observe Track.Fixed.P (run (row x) (clock Track.Fixed.P n i)) 0 n i

theorem literal (w : Word) (i : Nat) (l : i≤limit w.length) :
    observe Track.Fixed.P (run (seed Track.Fixed.P 0 w) (clock Track.Fixed.P w.length i))
        0 w.length i=
      iterateSource CTS.next (CTS.initial Track.Fixed.source (Weave.input w))
        (Code.elapsed (CTS.initial Track.Fixed.source (Weave.input w)) i) :=
  actual 0 Track.Fixed.nonempty Switch.Universal.even w l

theorem shown (x i : Nat) (l : i≤limit (Switch.Universal.word x).length) :
    tape x i=iterateSource CTS.next (CTS.initial Track.Fixed.source (Track.Fixed.tape x))
      (Code.elapsed (CTS.initial Track.Fixed.source (Track.Fixed.tape x)) i) :=
  literal (Switch.Universal.word x) i l

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem finite :
    let x := DoubleRelay.Bobbin.Universal.number p s
    let c := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    (∀ i≤limit (Switch.Universal.word x).length,
      tape x i=iterateSource CTS.next c (Code.elapsed c i)) ∧
    (Halts CTS.next CTS.halted c ↔ Halts (Two.step p) (Two.stopped p) s) :=
  ⟨shown _,Track.Fixed.correct p s⟩

end Rule30.TrackSpool.Quad.Universal
