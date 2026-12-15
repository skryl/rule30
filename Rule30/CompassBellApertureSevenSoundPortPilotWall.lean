import Rule30.CompassBellApertureSevenSoundPortPilotGate
import Rule30.CompassBellApertureSevenSoundOscillator

/-! The fixed detector needs no launch signal or timer. One plate,
present at any compatible time, also forces the earlier quiet trace. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Watched.Control.Seven.Edge

def station (t n : Nat) := Latch.origin t (13*n)
def arrival (t n : Nat) := t+(55+129*Latch.distance t (13*n))

variable {x : Row} {b : Int} {t n : Nat}

theorem westAt {a : Nat} (h : Lower x b a) (m : Nat) :
    Lower x (b-41*↑m) (a+m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [show b-41*↑(m+1:Nat)=b-41*↑m-41 by omega]
    exact ih.west

theorem armed (p : Plate (run x t) (station t n)) : Lower x 0 0 := by
  have a := westAt (Latch.initial p.1) (13*n)
  rw [site,Int.sub_self] at a
  exact a.phase (by omega)

theorem first (p : Plate (run x t) (station t n))
    (h : run x t (station t n+31)=true) (z : Clear (run x t) (station t n)) :
    Watched.Control.First x (arrival t n) := by
  obtain ⟨v,q⟩ := fires (launch p h z (Latch.distance t (13*n))).1
  refine ⟨by rw [arrival,run_add];exact v,?_⟩
  intro u l
  by_cases a : u≤t
  · exact Latch.before p.1 _ a
  rw [show u=t+(u-t) by omega,run_add]
  exact q _ (by unfold arrival at l;omega)

theorem signal (p : Plate (run x t) (station t n))
    (h : run x t (station t n+31)=true) (z : Clear (run x t) (station t n)) :
    Sound.Break x (arrival t n+1) :=
  Sound.failure (armed p) (first p h z)
    (by unfold arrival Latch.distance;omega) (by unfold arrival;omega)

theorem silent (p : Plate (run x t) (station t n))
    (h : run x t (station t n+31)=false) : Sound.Rings x := by
  apply Sound.quiet (armed p)
  rintro ⟨u,f⟩
  by_cases a : u≤t
  · exact Latch.before p.1 _ a f
  rw [show u=t+(u-t) by omega,run_add] at f
  exact absent (lock p h) ⟨_,f⟩

theorem veto (p : Plate (run x t) (station t n)) :
    ¬Watched.alarm.eventually (trial (run x t) (station t n+31) false) :=
  absent (lock (p.set false).1 (p.set false).2)

def fit (x : Row) (t n : Nat) : Row :=
  Latch.fit x t (station t n+30) (lay (station t n) 8 shell)

theorem mounted (x : Row) (t n : Nat) :
    Plate (run (fit x t n) t) (station t n) ∧
    ∀u≤t,∀i≥station t n+31-↑t+↑u, run (fit x t n) u i=run x u i := by
  obtain ⟨p,q⟩ := Latch.fitted x t (station t n+30) (lay (station t n) 8 shell)
  refine ⟨⟨?_,?_⟩,fun u hu i h => q u hu i (by omega)⟩
  · intro i
    rw [fit,p]
    change (if station t n-↑i≤station t n+30 then lay (station t n) 8 shell
      (station t n-↑i) else run x t (station t n-↑i))=_
    rw [if_pos (by omega),lower]
  intro i hi
  rw [fit,p]
  change _=(if station t n+1+↑i≤station t n+30 then lay (station t n) 8 shell
    (station t n+1+↑i) else run x t (station t n+1+↑i))
  rw [if_pos (by omega),upper]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
