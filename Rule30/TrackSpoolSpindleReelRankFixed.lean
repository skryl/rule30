import Rule30.TrackSpoolSpindleReelRankCounter
import Rule30.TrackSpoolDuoTwinFixed
import Rule30.DoubleRelayBobbinUniversalBinaryExact

/-!
The original fixed eight-rule source, with its actual two-counter
input encoder. All 96 epochs of the first two alphabet-controller
commands occur on one row. These commands are substeps of the
counter interpreter. The source halt equivalence is separate.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank.Fixed
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option maxHeartbeats 5000000
set_option maxRecDepth 4200

def alphabet := Weave.Counter.Small.symbols Universal.size
def machine := Weave.Counter.Small.machine Universal.program
def initial (x : Nat) := Weave.Counter.Small.input (Track.Fixed.start x)
def board (x : Nat) := Rank.row alphabet machine (initial x)
def sample (x : Nat) (i : Nat) := result alphabet machine (initial x) i

theorem turns : scale alphabet=23 := by
  rw [scale,alphabet,Universal.size_eq,Track.Alphabet.h]
  change (672986:Nat).log2+1+3=23
  have e : (672986:Nat).log2=19 :=
    Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt (by decide)).mpr (by decide)))
      ((Nat.le_log2 (by decide)).mpr (by decide))
  rw [e]

theorem readout (x i : Nat) :
    sample x i=observe Track.Fixed.P (board x) 23 23 (Switch.Universal.word x).length i := by
  rw [←turns]
  rfl

theorem layout (x : Nat) :
    board x=seed Track.Fixed.P (grid alphabet machine (initial x).length) 23 23
      (Switch.Universal.word x) := by
  rw [←turns]
  rfl

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem nonzero : Weave.Counter.chosen (Weave.Counter.order Universal.program Universal.entry)
    (Track.Fixed.start (Universal.number p s))≠0 := by
  rw [Weave.Counter.order,Duo.Twins.Fixed.entry]
  exact Nat.ne_of_gt (Duo.Twins.Fixed.positive p s)

theorem two :
    let x := Universal.number p s
    let w := initial x
    let y := CTS.initial Track.Fixed.source (Track.Fixed.input p s)
    (∀i,i≤96 → sample x i=iterateSource CTS.next y (Code.elapsed y i)) ∧
    represents alphabet machine (Track.step machine w) (sample x 48) ∧
    represents alphabet machine (Track.step machine (Track.step machine w)) (sample x 96) ∧
    (Halts CTS.next CTS.halted y ↔ Halts (Two.step p) (Two.stopped p) s) := by
  let x := Universal.number p s
  have f := Counter.two Universal.program (Track.Fixed.start x) (Universal.active p s)
    (nonzero p s)
  dsimp only at f
  rw [show scale (Weave.Counter.Small.symbols Universal.size)=23 from turns] at f
  exact ⟨f.1,f.2.1,f.2.2,Track.Fixed.correct p s⟩

end Rule30.TrackSpool.Spindle.Reel.Rank.Fixed
