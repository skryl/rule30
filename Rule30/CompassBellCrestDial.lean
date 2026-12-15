import Rule30.CompassBellCrestDialRead
import Rule30.CompassBellCrestDialSignal
import Rule30.CompassBellCrestAlignedSimulation

/-!
A table of finite comparisons may have input-dependent length.
Each supplied entry corresponds to one source pass. Equal pairs
past the last entry are implicit for the rest of time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Pulse (Word)
open Plan (Target)
open Plan.Target (window)
open Aligned (Before First frame)
open Watched (alarm)

structure System (p : Target) {Y : Type} (seed : Y → Word) where
  tests : Word → Stream
  start : ∀ y,tests (seed y)≠[]
  current : ∀ y d, Before p (p.start (seed y)) d →
    (Equal (tests (seed y)) d ↔ ¬ p.reports (frame p (p.start (seed y)) d))
  readout : Word → Nat → p.Frame
  accurate : ∀ y d, Before p (p.start (seed y)) d →
    readout (seed y) d=frame p (p.start (seed y)) d

namespace System
variable {p : Target} {Y : Type} {seed : Y → Word} (a : System p seed)

def Rel (s : p.Frame) (x : Row) :=
  ∃ y d,Before p (p.start (seed y)) d ∧ s=frame p (p.start (seed y)) d ∧
    x=scene (a.tests (seed y)) (seed y) d

def read (v : Word) := (recover v).map (fun r => a.readout r.1 r.2)

variable {y : Y} {d : Nat}

theorem live (h : Before p (p.start (seed y)) d) : Live (a.tests (seed y)) d := by
  intro i l
  exact (a.current _ _ (fun j g => h j (by omega))).mpr (h i l)

theorem first (h : First p (p.start (seed y)) d) :
    Watched.Control.First ((code a.tests).row (seed y)) (400*d+301) := by
  rw [encoded]
  apply hit
  exact ⟨a.live h.1,fun e => (a.current _ _ h.1).mp e h.2⟩

theorem clear (h : Before p (p.start (seed y)) d) {t : Nat} (l : t<400*d) :
    ¬alarm.fires (run ((code a.tests).row (seed y)) t) := by
  rw [encoded]
  exact silent (a.start _) (a.live h) _ _ l

def construction : p.Construction seed where
  enc := code a.tests
  det := alarm
  Rel := a.Rel
  init y := ⟨y,0,fun _ l => by omega,rfl,encoded _ _⟩
  read := a.read
  complete := by
    rintro _ _ ⟨y,d,h,rfl,rfl⟩
    exact ⟨_,by rw [read,Dial.complete (a.start y) (a.live h) (Nat.le_refl _),
      Option.map,a.accurate _ _ h]⟩
  sound := by
    rintro _ _ ⟨y,d,h,rfl,rfl⟩ R v e
    rw [read] at e
    rcases Dial.sound (a.start y) (a.live h) (w:=seed y) R with b|b
    · rw [b,Option.map,a.accurate _ _ h] at e
      exact Option.some.inj e.symm
    rw [b] at e;contradiction
  ticks _ := 400
  positive _ := by decide
  hit := by
    rintro _ _ ⟨y,d,h,rfl,rfl⟩ g
    refine ⟨301,by decide,?_⟩
    rw [scene,←run_add,←encoded]
    exact (a.first ⟨h,g⟩).1
  advance := by
    rintro _ _ ⟨y,d,h,rfl,rfl⟩ g
    have e := h.next g
    refine ⟨⟨y,d+1,e,(Aligned.more ..).symm,(another ..).symm⟩,?_⟩
    intro j l
    rw [scene,←run_add,←encoded]
    exact a.clear e (by omega)

theorem exact (y : Y) :
    alarm.eventually ((code a.tests).row (seed y)) ↔
      Halts CTS.next p.marked (CTS.initial p.prog (seed y)) :=
  (a.construction.correct y).symm

end System
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
