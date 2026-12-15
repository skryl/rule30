import Rule30.WatchHeadCanalGapSeal

/-! A window of n ticks followed by an unconditional shutdown.
The setup fixes the western part only. It can be used with any
eastern data or infinite continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)

def program (n : Nat) := List.replicate n false ++ shut
def wind (n : Nat) := control (program n)
def Origin (x : Row) (n : Nat) := West x (program n)

theorem capacity (n : Nat) : (program n).length=n+37 := by
  simp [program,length]

theorem settles (n i : Nat) : wind n (41*(n+37)+i)=ground 0 i := by
  rw [wind,←capacity,fixed]

theorem front (n : Nat) : program (n+1)=false::program n := by
  rw [program,List.replicate_succ,List.cons_append,program]

variable {n : Nat} {x : Row}

theorem Origin.low (p : Origin x (n+1)) : x 0=false := by
  rw [Origin,front] at p
  exact p.head

theorem Origin.restart (p : Origin x (n+1)) (z : x 1=false) :
    Origin (Rule30.step x) n := by
  rw [Origin,front] at p
  exact p.step (by simp [hit,z])

theorem Origin.closed (p : Origin x 0) : ¬Watched.alarm.eventually x :=
  permanent p

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
