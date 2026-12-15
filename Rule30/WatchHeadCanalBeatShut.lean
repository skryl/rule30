import Rule30.WatchHeadCanalBeatLoop

/-! A receiver which remains silent forever against arbitrary
eastern data, and presents two low clock cells every 36 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Compare (Clear)

def finish := List.replicate 27 true ++ ending

variable {x : Row} {n k : Nat}

theorem enter (p : West x (prepare finish)) :
    Clear x 27 ∧ Active (run x 27) 0 := by
  obtain ⟨a,b,h⟩ := West.hold p
  refine ⟨a,b,?_⟩
  let v := run x 27 7
  have f : Packet.Has (run x 27) 7 1 v.toNat := by
    intro i l
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    change v.toNat.testBit 0=v
    cases v <;> decide
  refine ⟨_,?_,h.append f⟩
  change Plan.Packed.join 1 6 42 v.toNat ∈ masks (phase 0)
  cases v <;> decide

theorem silent (p : West x (prepare finish)) : ¬Watched.alarm.eventually x := by
  rintro ⟨t,a⟩
  obtain ⟨h,e⟩ := enter p
  by_cases l : t<27
  · exact h t l a
  have v := (e.after (t-27)).next.1
  rw [←run_add,show 27+(t-27)=t by omega] at v
  exact v ((atZero _).mp a)

theorem port (p : West x (prepare finish)) (l : k%36=29 ∨ k%36=30) :
    run x k 0=false := by
  have u := ((enter p).2.after (k-27)).high
  rw [←run_add,show 27+(k-27)=k by omega] at u
  rw [u,cell]
  split
  · exact decide_eq_false (by omega)
  rcases (show (k-27-4)%12=10 ∨ (k-27-4)%12=11 by omega) with a|a <;>
    rw [clock,a] <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
