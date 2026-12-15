import Rule30.CompassBellCrestTempoFieldCarryTap

/-! Both taps affect every subsequent contact pair and the unphased Oak readout. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
open Pulse (Word)
open Recur
open Choral


open Rule30.HiddenTile
open Fir (view)

variable {x : Row} {m : Menu} {k i : Nat}

theorem bridge (h : Choral.Loaded m 0 x) (k : Nat) (e f : Bool) :
    Recur.Guard (release (send (Recur.gate x k) e f)) (Oak.drive.make (Choral.ground m (k+1)))
      (Recur.flip (emits m (x 0) k) e f) := by
  obtain ⟨g,p⟩ := h.live k
  rw [emits,Recur.state,←p]
  exact control g.covered e f

theorem resumed (h : Choral.Loaded m 0 x) (k : Nat) (e f : Bool) :
    let u := trace x k e f (period*(k+1))
    Choral.Loaded m (k+1) u ∧ u 0=Recur.flip (Recur.state m (x 0) (k+1)) e f := by
  have g := (bridge h k e f).returned
  rw [restored] at g
  dsimp only
  rw [show period*(k+1)=period*k+9182+(period-9182) by unfold period;omega,past]
  exact g

theorem later (h : Choral.Loaded m 0 x) (e f : Bool) (l : k<i) :
    let u := trace x k e f (period*i)
    Choral.Loaded m i u ∧ u 0=Recur.flip (Recur.state m (x 0) i) e f := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases p : i=k
    · subst i; exact resumed h k e f
    have g := ih (by omega)
    dsimp only
    rw [Nat.mul_succ,same _ _ _ _ (by unfold period;omega)]
    exact ⟨g.1.next.1,by rw [g.1.next.2,g.2,flipResult,Recur.state]⟩

theorem renewed (h : Choral.Loaded m 0 x) (e f : Bool) (l : k<i) :
    Contacts (trace x k e f (period*i+8614)) (-8614)
      (Recur.flip (Recur.state m (x 0) i) e f) (m i) := by
  obtain ⟨u,v⟩ := later h e f l
  have p := Choral.primed u.covered
  have g := (Recur.start p.1).arrive.2
  rw [p.2.1,v,depart,Fir.view_run,←run_add] at g
  rw [same _ _ _ _ (by unfold period;omega)]
  apply Carry.contacts
  intro j f
  have t := g j f
  rw [view,show (-7514:Int)+(0-1100+↑j)= -8614+↑j by omega] at t
  exact t

theorem diagnostic (h : Choral.Loaded m 0 x) (k : Nat) (e f : Bool) :
    Signals (trace x k e f) (amended (emits m (x 0)) k e f) := by
  intro j t l
  rw [amended]
  split
  · rename_i g
    rw [earlier _ _ (by unfold Recur.anchor period;omega)]
    exact h.signals _ _ l
  rename_i g
  by_cases p : j=k
  · subst j
    have u := (bridge h k e f).wave l
    rw [release,Fir.view_run,view,←run_add] at u
    rw [show Recur.anchor k+t=period*k+9182+(2+t) by unfold Recur.anchor;omega,past]
    exact u
  have r := later h e f (k:=k) (i:=j) (by omega)
  have u := r.1.transmit.wave l
  rw [Recur.out,Fir.view_run,view,←run_add,r.2,flipResult] at u
  rw [Recur.anchor,Nat.add_assoc,same _ _ _ _ (by unfold period;omega),emits,Recur.state]
  exact u

theorem edited (m : Menu) (k : Nat) (e f : Bool) :
    Signals (trace (Choral.initial m false) k e f) (amended (emits m false) k e f) := by
  have u := diagnostic (Choral.activated m false).1 k e f
  rwa [(Choral.activated m false).2] at u


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Tap
