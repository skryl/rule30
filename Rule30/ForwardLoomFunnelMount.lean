import Rule30.ForwardLoomFunnel
import Rule30.CompassBellApertureSevenSoundPortVertical

/-! The fit only specifies the cells below the incoming pin.
All rays from the incoming ray eastward are kept for all times. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (site lay Lower)
open Watched.Control.Seven.Edge.Sound (Break Rings failure)
open Packet

def span (t : Nat) := t+7
def level (t : Nat) := site (span t)
def lowerEdge (t : Nat) := level t+32
def line (t : Nat) := level t+33-↑t
def mount (x : Row) (t : Nat) :=
  Canal.Latch.fit x t (lowerEdge t) (lay (level t) 6 stock)

variable {x y : Row} {t r : Nat}

theorem reached (x : Row) (t : Nat) : Gate (run (mount x t) t) (level t) := by
  have e := (Canal.Latch.fitted x t (lowerEdge t) (lay (level t) 6 stock)).1
  constructor
  · intro j
    rw [mount,e]
    exact (if_pos (by unfold lowerEdge;omega : level t-↑j≤lowerEdge t)).trans
      (Canal.lower _ _ _ _)
  intro j h
  rw [mount,e]
  symm
  exact (if_pos (by unfold lowerEdge;omega : level t+1+↑j≤lowerEdge t)).trans
    (Canal.upper _ _ _ _)

theorem retained (x : Row) (t : Nat) (j : Int) (e : line t≤j) :
    mount x t j=x j :=
  (Canal.Latch.fitted x t (lowerEdge t) (lay (level t) 6 stock)).2 0 (Nat.zero_le _)
    j (by unfold line lowerEdge at *;omega)

theorem arrival (x : Row) (t : Nat) :
    run (mount x t) t (level t+33)=run x t (level t+33) :=
  (Canal.Latch.fitted x t (lowerEdge t) (lay (level t) 6 stock)).2 t
    (Nat.le_refl t) _ (by unfold lowerEdge;omega)

theorem reset (h : Gate (run x t) (level t)) :
    Lower (run x t) (Canal.Latch.origin t 0) 8 := by
  have p := h.1.west.west
  rw [show level t-41-41=Canal.Latch.origin t 0 by
    unfold level span site Canal.Latch.origin Canal.Latch.distance site;omega] at p
  exact p

theorem start (h : Gate (run x t) (level t)) : Lower x 0 0 := Canal.Latch.initial (reset h)

theorem before (h : Gate (run x t) (level t)) (k : Nat) (e : k≤t) :
    ¬Watched.alarm.fires (run x k) := Canal.Latch.before (reset h) k e

def delay (t : Nat) := 57+129*span t
def date (t : Nat) := t+delay t+1

theorem send (h : Gate (run x t) (level t)) (a : run x t (level t+33)=true) :
    Watched.Control.First x (t+delay t) := by
  obtain ⟨p,q⟩ := Canal.fires (report (h.read a) (span t)).1
  refine ⟨by rw [run_add];exact p,?_⟩
  intro i l
  by_cases u : i≤t
  · exact before h i u
  rw [show i=t+(i-t) by omega,run_add]
  exact q _ (by unfold delay at l;omega)

theorem success (h : Gate (run x t) (level t)) (a : run x t (level t+33)=true) :
    Break x (date t) :=
  failure (start h) (send h a) (by unfold delay span;omega) (by unfold delay span;omega)

theorem stop (h : Gate (run x t) (level t)) (a : run x t (level t+33)=false) :
    Rings x := by
  apply Watched.Control.Seven.Edge.Sound.quiet (start h)
  rintro ⟨i,e⟩
  by_cases l : i≤t
  · exact before h i l e
  rw [show i=t+(i-t) by omega,run_add] at e
  exact Canal.absent (Funnel.quiet (h.read a)) ⟨_,e⟩

end Rule30.ForwardLoom.Funnel
