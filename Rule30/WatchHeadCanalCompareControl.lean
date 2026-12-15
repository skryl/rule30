import Rule30.WatchHeadCanalCompareReport

/-! A physical two-way intervention on the gate computed from the
two independent positions. No intervention enters the alarm theorem. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

variable (o : Op) (m n : Nat)

def observed := run (board o m n) (probe o).1

theorem computed :
    observed o m n (location o m n)= !result o m n := by
  rw [←evaluated]
  exact (contact (earliest o m n)).2.1

def changed := flip (observed o m n) (location o m n)

theorem intervention : Decision (changed o m n) (!result o m n)
    (duration o (which m n) true+1677*min m n) := by
  rw [←evaluated]
  exact receive (contact (earliest o m n)).2.2.2

theorem ordinary :
    Watched.alarm.eventually (observed o m n) ↔ result o m n=true := by
  rw [←evaluated]
  exact (receive (contact (earliest o m n)).2.2.1).event

theorem controls (bit : Bool) :
    Watched.alarm.eventually (trial (observed o m n) (location o m n) bit) ↔ bit=false := by
  by_cases e : bit=observed o m n (location o m n)
  · rw [e,identity,ordinary,computed]
    simp
  have h : bit= !observed o m n (location o m n) := by
    cases bit <;> cases g : observed o m n (location o m n) <;> simp_all
  rw [h]
  change Watched.alarm.eventually (changed o m n) ↔ _
  rw [(intervention o m n).event,computed]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
