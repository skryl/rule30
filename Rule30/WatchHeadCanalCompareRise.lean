import Rule30.WatchHeadCanalCompareCode
import Rule30.CompassBellCrestRiseSeparate

/-! The six-phase Rise source has an alarm from two independently
placed cells. It sees only the two counts. It cannot reconstruct
a source word with its original order. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
open Rule30.Rotor.Front.Pair.Compass
open Bell.Crest.Scan

def count (v : Bool) (w : List Bool) := (Rise.parse w).count v
def rise := panel .ne (count true) (count false)

theorem riseLayout (w : List Bool) :
    rise.row (Rise.seed w)=board .ne (w.count true) (w.count false) := by
  rw [rise,installed,count,count,Rise.parsed]

theorem riseAlarm (w : List Bool) :
    Watched.alarm.eventually (rise.row (Rise.seed w)) ↔ Rise.reaches (Rise.seed w) := by
  rw [riseLayout,reports,result,decide_eq_true_eq,Rise.reaches,Rise.classification]

theorem riseLanguage : ¬Ring.Peak.Color.regular
    (fun w => Watched.alarm.eventually (rise.row w)) :=
  Rise.nonregular 0 (fun m n => riseAlarm (Rise.scaled 0 m n))

theorem riseLong (h m n : Nat) :
    Rise.Ready (Rise.scaled h m n) h ∧
    (Watched.alarm.eventually (rise.row (Rise.seed (Rise.scaled h m n))) ↔ m≠n) :=
  ⟨Rise.reserved h m n,(riseAlarm _).trans (Rise.difference h m n)⟩

theorem forgets : rise.row (Rise.seed [true,false])=rise.row (Rise.seed [false,true]) := by
  rw [riseLayout,riseLayout]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
