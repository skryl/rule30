import Rule30.ForwardLoomBeaconVeto

/-! The stationary oscillator is read at every ordinary tick.
The number of successful trials comes from the first occupied
slot. There is no last trial in the clock. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal.Compare (base)
open Watched.Control (First)
open Watched.Control.Seven.Edge.Sound (Break Rings failure quiet)
open Watched.Control.Seven.Edge.Sound.Port (West Armed)

def count (n : Nat) := 37+8*n+129*depth n
def date (n : Nat) := 506+104*n+1677*depth n

variable {x : Row} {n t : Nat} {v : Bool}

theorem Past.guard (h : Past x n) (l : t≤epoch n+98) :
    West (run base t) (run x t) 435 :=
  (West.move h t).trim (by have := room n;omega)

theorem Past.silent (h : Past x n) (l : t≤epoch n+98) :
    ¬Watched.alarm.fires (run x t) := by
  have u := h.guard l
  have a := (Watched.Control.Seven.Edge.Sound.Port.restored 1 t).far 12
  change ¬Canal.hit (run base t) 0 at a
  rw [Canal.atZero,Canal.hit,←u _ (by decide),←u _ (by decide)]
  exact a

theorem Past.lower (h : Past x n) : Canal.Lower x 0 0 :=
  (West.trim h (by have := room n;omega)).copy (Canal.Compare.intact 0)

theorem Past.armed (h : Past x n) : Armed x :=
  ⟨h.lower,fun i l => h.silent (by omega)⟩

theorem Preset.arrival (h : Preset x n true) :
    First x (date n-1) ∧ Canal.Pulse (run x (date n-1)) 0 := by
  obtain ⟨⟨a,q⟩,r⟩ := h.inlet.send
  rw [show date n-1=position n true+lag n 407 by
      rw [position,show age (some true)=98 from rfl];unfold date epoch lag;omega,run_add]
  refine ⟨⟨by rw [run_add];exact a,?_⟩,r⟩
  intro i l
  by_cases v : i<position n true
  · exact h.1.silent (Nat.le_of_lt v)
  rw [show i=position n true+(i-position n true) by omega,run_add]
  exact q _ (by omega)

theorem Preset.report (h : Preset x n true) : Break x (date n) := by
  have a := failure h.1.lower h.arrival.1 (by unfold date;omega) (by unfold date;omega)
  rwa [show date n-1+1=date n by unfold date;omega] at a

theorem Preset.never (h : Preset x n false) : Rings x := by
  apply quiet h.1.lower
  rintro ⟨i,f⟩
  by_cases v : i<position n false
  · exact h.1.silent (Nat.le_trans (Nat.le_of_lt v)
      (by rw [position,show age (some false)=6 from rfl];omega)) f
  rw [show i=position n false+(i-position n false) by omega,run_add] at f
  exact h.inlet.stop ⟨_,f⟩

open Watched.Control.Seven.Edge.Sound.Port (Clear sample test necessary characterize)

theorem Preset.trials (h : Preset x n true) :
    Clear x (count n) ∧ sample x (count n)=false := by
  apply necessary h.1.armed
  rw [show test (count n)+8=date n by unfold test count date;omega]
  exact h.report

theorem Preset.forever (h : Preset x n false) : ∀ k,sample x k=true :=
  (characterize h.1.armed).2.2.mp h.never

end Rule30.ForwardLoom.Beacon
