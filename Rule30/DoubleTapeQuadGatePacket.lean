import Rule30.DoubleTapeQuadGateDetect

/-!
Both enabled and disabled tests return the original register
before releasing the payload. Every input supplies the same
number of neutral table pairs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
open Ruler Routing.Op Watch
set_option Elab.async false

structure Probe where
  enabled : Bool
  target : State
  deriving DecidableEq, Repr

def Probe.enter (p : Probe) := pre p.target false
def Probe.leave (p : Probe) (r : State) := unpre p.target false (arm p.enabled r)

def delay (k : Nat) := 9990+6660*k
def mount (k : Nat) (p : Probe) (y : Row) :=
  (table p.enter).make (start p.enabled (2*k) ((table p.leave).make y))

def Window (k : Nat) (p : Probe) (x : Row) (q : State) :=
  Begin (2*k) p.enabled (run x 3330) (p.enter q)

variable {k t u : Nat} {x y : Row} {q r : State} {p s : Probe}

theorem Probe.restore (p : Probe) (q : State) :
    p.leave (arm p.enabled (p.enter q))=q := by
  cases p
  decide +revert +kernel

theorem neutral (k : Nat) (a : Down x (fill (2*k) y)) (h : Mode x q) :
    Down (run x (6660*k)) y ∧ Mode (run x (6660*k)) q := by
  induction k generalizing x with
  | zero => exact ⟨a,h⟩
  | succ k ih =>
    rw [Nat.mul_succ,fill,fill] at a
    obtain ⟨b,g⟩ := transfer a h
    obtain ⟨e,w⟩ := transfer b g
    rw [skip_twice] at w
    rw [Nat.mul_succ,Nat.add_comm,show 6660=3330+3330 by rfl,run_add,run_add]
    exact ih e w

theorem issue (a : Down x (mount k p y)) (h : Mode x q) :
    Window k p x q ∧ Down (run x (delay k)) y ∧ Mode (run x (delay k)) q := by
  rw [mount] at a
  obtain ⟨b,v⟩ := transfer a h
  refine ⟨beginHere b v,?_⟩
  rw [start] at b
  obtain ⟨c,w⟩ := transfer b v
  obtain ⟨d,u⟩ := neutral k c w
  have g := transfer d u
  rw [Probe.restore,←run_add,←run_add,←run_add] at g
  rw [show delay k=3330+(3330+(6660*k+3330)) by unfold delay;omega]
  exact g

theorem Window.check (a : Window k p x q) :
    (alarm (2*k)).fires (run x 3330) ↔ p.enabled=true ∧ q=p.target := by
  rw [Begin.mark a,Probe.enter,selected]

theorem Window.before (a : Window k p x q) (k0 : 0<k) (l : t<3330) :
    ¬(alarm (2*k)).fires (run x t) :=
  Begin.earlier a l (by omega)

theorem Window.exact (a : Window k p x q) (b : Window k s (run x u) r)
    (k0 : 0<k) (room : u≤13320*k+1) (lt : t<u) :
    (alarm (2*k)).fires (run x t) ↔ t=3330 ∧ p.enabled=true ∧ q=p.target := by
  by_cases e : t<3330
  · exact iff_of_false (a.before k0 e) (by omega)
  have g : Begin (2*k) s.enabled (run (run x 3330) u) (s.enter r) := by
    rw [←run_add,Nat.add_comm,run_add];exact b
  have z := Begin.exact a g (by omega) (by omega : t-3330<u)
  rw [←run_add,show 3330+(t-3330)=t by omega,Probe.enter,selected] at z
  exact z.trans (and_congr (by omega) .rfl)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
