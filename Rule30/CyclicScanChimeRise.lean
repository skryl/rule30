import Rule30.CyclicScanChimeDate
import Rule30.CompassBellCrestRiseSeparate
import Rule30.DrainUnique

/-! A nonregular growing cyclic tag family. Each original walk letter switches just its own block. The physical receiver tests one fixed column on every tick. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Rotor.Front.Pair.Compass
open Bell.Crest.Scan.Rise (seed reaches)

def walk : Encoding where
  left := Difference.nonzero.left
  right := Difference.nonzero.right
  start v := Difference.nonzero.start (Bell.Crest.Scan.Rise.parse v)
  data v := Difference.nonzero.data (Bell.Crest.Scan.Rise.parse v)

def report (v : List Bool) := ∃t,seen (walk.row v) t

theorem placed (w : List Bool) :
    walk.row (seed w)=Difference.nonzero.row w := by
  change Difference.nonzero.row (Bell.Crest.Scan.Rise.parse (seed w))=_
  rw [Bell.Crest.Scan.Rise.parsed]

theorem trigger (w : List Bool) :
    report (seed w) ↔ reaches (seed w) := by
  rw [report,placed,Bell.Crest.Scan.Rise.reaches,Bell.Crest.Scan.Rise.classification]
  change (∃t,seen ((Difference.code w.length).row (Difference.twice w)) t) ↔ _
  rw [correct,(Difference.doubled w).2]
  have size : w.length=w.count true+w.count false := by
    induction w with
    | nil => rfl
    | cons a v ih => cases a <;> simp [List.count_cons,ih] <;> omega
  omega

theorem halts (w : List Bool) :
    report (seed w) ↔
      Halts CTS.next CTS.halted (Drain.initial Bell.Crest.Scan.Rise.target (seed w)) := by
  rw [trigger,Bell.Crest.Scan.Rise.reaches,Drain.exhaustion]

theorem hard : ¬Ring.Peak.Color.regular report :=
  Bell.Crest.Scan.Rise.nonregular 0 (fun _ _ => trigger _)

theorem timed (w : List Bool) (t : Nat) :
    first (walk.row (seed w)) t ↔
    (2*w.count true<w.length ∧ t=1223+14280*w.length+2652*w.count true) ∨
    (w.length<2*w.count true ∧ t=1273+15606*w.length) := by
  rw [placed]
  change first ((Difference.code w.length).row (Difference.twice w)) t ↔ _
  rw [reading]
  change Difference.firstAt (Difference.nonzero.row w) (t+1) ↔ _
  rw [Difference.unequalReading]
  omega

theorem delay (d m n : Nat) :
    let w := Bell.Crest.Scan.Rise.scaled d m n
    Bell.Crest.Scan.Rise.Ready w d ∧ (report (seed w) ↔ m≠n) := by
  exact ⟨Bell.Crest.Scan.Rise.reserved d m n,
    (trigger _).trans (Bell.Crest.Scan.Rise.difference d m n)⟩

end Rule30.CyclicScan.Chime
