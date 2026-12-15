import Rule30.CompassBellCrestTempoFieldCarryChoralStream

/-! The marked second head is a physical bit at site −8580.
The two observation windows and their waits are actual Queue
contacts in the unmodified orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Fir (view)
open Recur.Tag (reports)

def second (x : Row) (k : Nat) := period*k+8614+delay (Recur.gate x k 0)
def raw (x : Row) (k : Nat) := run x (second x k) (-8580)
def seed (w : Word) := initial (Chime.menu w) false

variable {x : Row} {m : Menu}

theorem Loaded.aperture (h : Loaded m 0 x) (k : Nat) :
    Strip (run x (period*k+8614)) (-8614) 488
      (image (Recur.state m (x 0) k) (m k)) := by
  obtain ⟨g,q⟩ := h.live k
  have p := primed g.covered
  have r := (Recur.start p.1).arrive.2
  rw [p.2.1,q,depart,Recur.gate,Rule30.HiddenTile.Fir.view_run,←run_add,←run_add] at r
  intro i l
  have f := r i l
  rw [view,show period*k+7514+1100=period*k+8614 by omega,
    show (-7514:Int)+(0-1100+↑i)= -8614+↑i by omega] at f
  exact f

theorem Loaded.facts (h : Loaded m 0 x) (k : Nat) :
    let a := Recur.state m (x 0) k
    let b := m k
    let u := run x (period*k+8614)
    let v := run x (second x k)
    Contacts u (-8614) a b ∧ u (-8577)=(!a) ∧ v (-8581+↑(delay a))=b ∧
      v (-8586)=a ∧ v (-8585)=(!b) ∧ raw x k=(a&&b) := by
  have p := h.aperture k
  let a := Recur.state m (x 0) k
  have f := Duo.rolled p (delay a)
  have d := Carry.date a
  have e := imageFacts a (m k)
  have v := Carry.bands a (m k)
  dsimp only
  rw [raw,second,(h.live k).2,run_add x (period*k+8614)]
  refine ⟨Carry.contacts p,?_,?_,?_,?_,?_⟩
  · exact (p 37 (by decide)).trans v.2.1
  · have r := (f 33 (by omega)).trans v.2.2
    rw [show (-8614:Int)+↑(delay a)+↑(33:Nat)= -8581+↑(delay a) by omega] at r
    exact r
  · have r := (f (28-delay a) (by omega)).trans e.1
    rw [show (-8614:Int)+↑(delay a)+↑(28-delay a:Nat)= -8586 by omega] at r
    exact r
  · have r := (f (29-delay a) (by omega)).trans e.2.1
    rw [show (-8614:Int)+↑(delay a)+↑(29-delay a:Nat)= -8585 by omega] at r
    exact r
  have r := (f (34-delay a) (by omega)).trans e.2.2
  rw [show (-8614:Int)+↑(delay a)+↑(34-delay a:Nat)= -8580 by omega] at r
  exact r

theorem loaded (w : Word) :
    Loaded (Chime.menu w) 0 (seed w) ∧ seed w 0=false := activated _ _

theorem read (w : Word) (k : Nat) :
    raw (seed w) k=(Chime.current w k&&Chime.menu w k) := by
  have h := ((loaded w).1.facts k).2.2.2.2.2
  rwa [(loaded w).2] at h

theorem marked (w : Word) (k : Nat) :
    raw (seed w) k=true ↔ Chime.target.marked (Chime.go (Chime.start w) (Chime.date w k+1)) := by
  rw [read,Chime.atOne]

theorem signals (w : Word) : Signals (run (seed w)) (emits (Chime.menu w) false) :=
  independent _ _

theorem sameReports (w : Word) (t : Nat) :
    reports (seed w) t ↔ reports (Chime.seed w) t := by
  simp only [reports,(signals _).pair,Chime.seed,(Recur.independent _ _).pair]

theorem known (w : Word) :
    Rotor.Front.Pulse.eventuallyRepeats (seed w) ∧ ∀i>1,seed w i=false := by
  constructor
  · exact periodic (Chime.menu w) false (n:=w.length) (k:=3) (by decide) (Chime.periodMenu w)
  intro i g
  simp [seed,initial,Two.Feedback.Five.Guarded.seed,
    show ¬i<0 by omega,show i≠0 by omega,show i≠1 by omega]


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
