import Rule30.CompassBellCrestGridSeriesNoise

/-!
An early physical decision in the first occupied period is
causal for the ultimate stationary verdict. On an ordinary run
the bit is read only. Forcing it describes a diagnostic orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank)
variable (a : Bank)

def early := run (layout a) 151
def pinSite := location .gt (first a) (second a)

theorem earlyBit : early a (pinSite a)=(!decide a.hit) := by
  have q := contact (front (m:=first a) (active a).1 (active a).2)
  have z := q.2.1
  rw [pin,evaluated,result] at z
  have w : decide (second a<first a)=decide a.hit := by
    simp only [decide_eq_decide,order]
  rw [w] at z
  exact z

theorem earlyEvent : Watched.alarm.eventually (early a) ↔ a.hit := by
  have q := contact (front (m:=first a) (active a).1 (active a).2)
  have z := (receive q.2.2.1).event
  rw [evaluated,result,decide_eq_true_eq] at z
  exact z.trans (order a)

theorem toggled : Watched.alarm.eventually (flip (early a) (pinSite a)) ↔ ¬a.hit := by
  have q := contact (front (m:=first a) (active a).1 (active a).2)
  have z := (receive q.2.2.2).event
  rw [evaluated,result,Bool.not_eq_true',decide_eq_false_iff_not] at z
  exact z.trans (not_congr (order a))

theorem causal (v : Bool) :
    Watched.alarm.eventually (trial (early a) (pinSite a) v) ↔ v=false := by
  by_cases e : v=early a (pinSite a)
  · rw [e,identity,earlyEvent,earlyBit];simp
  have z : v=(!early a (pinSite a)) := by
    cases v <;> cases g : early a (pinSite a) <;> simp_all
  rw [z]
  change Watched.alarm.eventually (flip (early a) (pinSite a)) ↔ _
  rw [toggled,earlyBit];simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
