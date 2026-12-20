import Rule30.TrackSpoolSwitchRun
import Rule30.DoubleRelayBobbinTrackFixed

/-! Specialize the finite observation theorem to the one fixed
universal eight-rule source. The source halt equivalence is given
separately from the finite physical observation bound. -/
namespace Rule30.TrackSpool.Switch.Universal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3000

theorem even : Track.Fixed.P.length%2=0 := by
  rw [Track.Fixed.P,Track.Binary.payload,Track.Alphabet.program_length,Track.Alphabet.size,
    Nat.mul_assoc];omega

def word (x : Nat) := Track.Binary.word DoubleRelay.Bobbin.Universal.program (Track.Fixed.start x)
def row (x : Nat) := seed Track.Fixed.P 0 (word x)
def tape (x i : Nat) := observe Track.Fixed.P
  (run (row x) (clock Track.Fixed.P (word x).length i)) 0 (word x).length i

theorem literal (w : Word) (i : Nat) (l : i≤limit w.length) :
    observe Track.Fixed.P (run (seed Track.Fixed.P 0 w) (clock Track.Fixed.P w.length i))
        0 w.length i=
      iterateSource CTS.next (CTS.initial Track.Fixed.source (Weave.input w))
        (Code.elapsed (CTS.initial Track.Fixed.source (Weave.input w)) i) :=
  actual 0 Track.Fixed.nonempty even w l

theorem shown (x i : Nat) (l : i≤limit (word x).length) :
    tape x i=iterateSource CTS.next (CTS.initial Track.Fixed.source (Track.Fixed.tape x))
      (Code.elapsed (CTS.initial Track.Fixed.source (Track.Fixed.tape x)) i) :=
  literal (word x) i l

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem finite :
    let x := DoubleRelay.Bobbin.Universal.number p s
    let c := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    (∀ i≤limit (word x).length,tape x i=iterateSource CTS.next c (Code.elapsed c i)) ∧
    (Halts CTS.next CTS.halted c ↔ Halts (Two.step p) (Two.stopped p) s) :=
  ⟨shown _,Track.Fixed.correct p s⟩

end Rule30.TrackSpool.Switch.Universal
