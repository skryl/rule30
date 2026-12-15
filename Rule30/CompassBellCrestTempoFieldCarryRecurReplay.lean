import Rule30.CompassBellCrestTempoFieldCarryRecurEdit

/-! One altered control changes every later real Queue head.
All raw changes are covered through the complete stationary trace. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
open Pulse (Word)
open Rule30.HiddenTile
open Fir (view)

def amended (b : Nat → Bool) (k : Nat) (e f : Bool) (i : Nat) :=
  if i<k then b i else flip (b i) e f

variable {x : Row} {m : Menu} {k i : Nat}

theorem Loaded.bridge (h : Loaded m 0 x) (k : Nat) (e f : Bool) :
    Guard (release (send (gate x k) e f)) (Oak.drive.make (ground m (k+1)))
      (flip (emits m (x 0) k) e f) := by
  obtain ⟨g,p⟩ := h.live k
  rw [emits,state,←p]
  exact control g.covered e f

theorem Loaded.resumed (h : Loaded m 0 x) (k : Nat) (e f : Bool) :
    let u := trace x k e f (period*(k+1))
    Loaded m (k+1) u ∧ u 0=flip (state m (x 0) (k+1)) e f := by
  have g := (h.bridge k e f).returned
  rw [restored] at g
  dsimp only
  rw [show period*(k+1)=period*k+1668+(period-1668) by unfold period;omega,past]
  exact g

theorem Loaded.later (h : Loaded m 0 x) (e f : Bool) (l : k<i) :
    let u := trace x k e f (period*i)
    Loaded m i u ∧ u 0=flip (state m (x 0) i) e f := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases p : i=k
    · subst i; exact h.resumed k e f
    have g := ih (by omega)
    dsimp only
    rw [Nat.mul_succ,same _ _ _ _ (by unfold period;omega)]
    exact ⟨g.1.next.1,by rw [g.1.next.2,g.2,flipResult,state]⟩

theorem Loaded.renewed (h : Loaded m 0 x) (e f : Bool) (l : k<i) :
    let u := trace x k e f (period*i)
    Contacts (run u 1100) (-1100) (flip (state m (x 0) i) e f) (m i) := by
  dsimp only
  rw [←(h.later e f l).2]
  exact (Recur.facts (h.later e f l).1.covered).1

theorem Loaded.diagnostic (h : Loaded m 0 x) (k : Nat) (e f : Bool) :
    Signals (trace x k e f) (amended (emits m (x 0)) k e f) := by
  intro j t l
  rw [amended]
  split
  · rename_i g
    rw [fixed _ _ (by unfold anchor period;omega)]
    exact h.signals _ _ l
  rename_i g
  by_cases p : j=k
  · subst j
    have u := (h.bridge k e f).wave l
    rw [release,Fir.view_run,view,←run_add] at u
    rw [show anchor k+t=period*k+1668+(7516+t) by unfold anchor;omega,past]
    exact u
  have r := h.later e f (k:=k) (i:=j) (by omega)
  have u := r.1.transmit.wave l
  rw [out,Fir.view_run,view,←run_add,r.2,flipResult] at u
  rw [anchor,Nat.add_assoc,same _ _ _ _ (by unfold period;omega),emits,state]
  exact u

theorem edited (m : Menu) (k : Nat) (e f : Bool) :
    Signals (trace (initial m false) k e f) (amended (emits m false) k e f) := by
  have u := (activated m false).1.diagnostic k e f
  rwa [(activated m false).2] at u

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
