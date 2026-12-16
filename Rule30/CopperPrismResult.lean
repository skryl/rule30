import Rule30.CopperPrismRetry

/-! All non-reaches are silent for all time in every installation. A reach gives arbitrarily late consecutive successful installations. In the last of them every prior 0110 is present and silent. The parameter selects an installation, and is not eliminated. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
def Heard (j : Nat) := Watched.alarm.eventually (x p w j)

theorem exactSignal (j : Nat) : Heard p w j ↔ Flag.front (tape p w j) :=
  (alarm p w j).trans (front p w j).symm

theorem sound {j : Nat} (h : Heard p w j) : Yes p w :=
  honest p w ((alarm p w j).mp h)

theorem noFalse (h : ¬Yes p w) (j t : Nat) :
    ¬Watched.alarm.fires (run (x p w j) t) :=
  fun g => h (sound p w (j:=j) ⟨t,g⟩)

theorem blocked (h : ¬Yes p w) (j t r : Nat) :
    ¬Queue.Tower.Sentry.Canal.Pulse (run (x p w j) t) (41*↑r) := by
  intro e
  have y := (e.arrival r).1.1
  rw [Int.sub_self,←run_add] at y
  apply noFalse p w h j (t+129*r)
  have a : Copper.place (x p w j) 0=x p w j := by
    funext i; rw [Copper.place,Int.zero_add]
  rw [←a]
  exact (CopperGuard.Two.hitAt _ _ _).mpr y

theorem retry {i : Nat} {u : Tape} (h : stream p w i=none::u) :
    let j := i+1+u.length
    Heard p w j ∧ Heard p w (j+1) ∧
      observed p w j i=Flag.mark ∧ observed p w (j+1) i=Flag.mark ∧
      observed p w (j+1) j=Flag.mark ∧
      (∀ t, ¬Watched.alarm.fires (edited p w (j+1) t)) := by
  obtain ⟨z,a,b⟩ := children p w i h
  let j := i+1+u.length
  have c : Mark p w i := ⟨_,h⟩
  have d : Mark p w j := ⟨_,a⟩
  have e : Mark p w (j+1) := ⟨_,b⟩
  have l : i<j := by unfold j;omega
  exact ⟨(alarm p w j).mpr d,(alarm p w _).mpr e,four p w j l c,
    four p w (j+1) (by omega) c,four p w (j+1) (by omega) d,veto p w _ e⟩

theorem family : Yes p w ↔ ∃ j, Heard p w j := by
  constructor
  · intro h
    obtain ⟨j,_,e⟩ := consecutive p w h 0 1
    exact ⟨j,(alarm p w _).mpr (e 0 (by decide))⟩
  rintro ⟨j,e⟩
  exact sound p w e

theorem trains : Yes p w ↔ ∀ floor n, ∃ i≥floor, ∀ r≤n, Heard p w (i+r) := by
  constructor
  · intro h floor n
    obtain ⟨i,l,e⟩ := consecutive p w h floor (n+1)
    exact ⟨i,l,fun r h => (alarm p w _).mpr (e r (by omega))⟩
  intro h
  obtain ⟨i,_,e⟩ := h 0 0
  exact sound p w (e 0 (Nat.le_refl _))

theorem retryBank (h : Yes p w) (floor n : Nat) :
    ∃ i≥floor, let j := i+n
               let a := socket p w j
               Watched.Control.First (x p w j) a.due ∧
                 (∀ t, ¬Watched.alarm.fires (edited p w j t)) ∧
                 ∀ r<n, observed p w j (i+r)=Flag.mark ∧
                   a.time (input w) (command (i+r)+3)<a.tick ∧
                   ∀ t≤a.time (input w) (command (i+r)+3),
                     ¬Watched.alarm.fires (run (x p w j) t) ∧
                     edited p w j t=run (x p w j) t := by
  obtain ⟨i,l,e⟩ := consecutive p w h floor (n+1)
  have a := e n (Nat.lt_succ_self n)
  exact ⟨i,l,first p w _ a,veto p w _ a,fun r z =>
    missed p w _ (by omega) (e r (by omega)) a⟩

end Rule30.Copper.Prism
