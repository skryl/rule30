import Rule30.CompassBellApertureSevenSoundLanding

/-! A guard that does not constrain the eastern tail on the
negative branch. The lock check follows Canal.Latch.dark. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Shell
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

variable {x : Row} {b : Int}

def lock : Nat → Stage → List Stage → Bool
  | t,d,[] => decide (11≤d.width) && d.free.all (fun v => sleeps t (d.val v))
  | t,d,e::es => d.valid e t && lock (t+1) e es

theorem dark {d : Stage} {ds : List Stage} {t : Nat} (h : Lower x b t)
    (p : d.holds x b) (q : lock t d ds=true) : Off x b := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨y,hy,u⟩ := p
    rw [lock,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    have k := q.2 y hy
    rw [sleeps,decide_eq_true_eq] at k
    apply Canal.Locked.forever (t:=t)
    refine ⟨h,d.val y%2^11,k,?_⟩
    intro i hi
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact u i (by omega)
  | cons e es ih =>
    rw [lock,Bool.and_eq_true] at q
    obtain ⟨a,f,k⟩ := Stage.advance h p q.1
    have w : Canal.trace x b t 1 := by
      exact ⟨fun i hi => by rw [show i=0 by omega];exact ⟨h,a⟩,f⟩
    exact w.off (ih f k q.2)

end Rule30.Watched.Control.Seven.Edge.Sound.Shell
