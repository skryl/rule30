import Rule30.WatchHeadCanalChimeExtension

/-! Prepare any desired number of stations from an initially blank
region. A zero input suppresses all later reports. Each assumption
on the duration is known at installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead.Extension
open Watched.Control.Seven.Edge
open Sound

variable (t : Nat)

theorem returning (v : 41<t) :
    Break (assembled t true) (t+1168+129*depth t+1) := by
  have a : Port.Armed (assembled t true) :=
    ⟨west t true,fun i l => before t true i (by omega)⟩
  have q : Quiet (assembled t true) (t+1168) := by
    intro i l
    by_cases e : i≤t
    · exact before t true i e
    rw [show i=t+(i-t) by omega,run_add,arrival]
    exact (Chime.first (depth t)).2 _ (by unfold stamp;omega)
  have u := packetAt t 0
  rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] at u
  exact (Return.signal (n:=depth t) a q ⟨fun i _ => u.1 i,u.2⟩).1

theorem quiet : Rings (assembled t false) := by
  apply Sound.quiet (west _ _)
  rintro ⟨i,h⟩
  by_cases l : i≤t
  · exact before t false _ l h
  rw [show i=t+(i-t) by omega,run_add,arrival] at h
  have g := negative (depth t) (depth t) (i-t)
  rw [site,Int.sub_self] at g
  exact g ((atZero _).mp h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead.Extension
