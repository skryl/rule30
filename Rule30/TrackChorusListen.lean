import Rule30.TrackChorusGap

namespace Rule30.TrackChorus
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open HiddenTile.Ivy.Fifo (line config)
open ForwardLoom.Spur (heads)
open TrackClock (gap accepts hit strobes reports)
open TrackStack (Cycle Aligned UnitState Boot tape)

/-- Numbering is a proof device. Each event waits only for the next
high of the one-bit input, without a timetable. -/
inductive Heard (z : Nat → Bool) : Nat → Nat → Prop
  | first {t} (f : First (fun i => z i=true) 0 t) : Heard z 0 t
  | next {k s t} (v : Heard z k s) (f : First (fun i => z i=true) (s+1) t) :
      Heard z (k+1) t

variable {P : CTS.Program} {u : Word} {k t s : Nat} (h : u≠[])

include h in
theorem initial (P : CTS.Program) :
    First (fun i => atZero P u i=true) 0 (arrival P u 0) := by
  refine ⟨Nat.zero_le _,(hear h P).mpr ⟨0,by intro i l;omega,rfl⟩,?_⟩
  intro i _ f v
  obtain ⟨k,_,rfl⟩ := (hear h P).mp v
  cases k with
  | zero => omega
  | succ k => exact (Nat.not_lt.mpr (Nat.le_of_lt (ordered P u (by omega)))) f

include h in
theorem next (p : Prior P u (k+1)) :
    First (fun i => atZero P u i=true) (arrival P u k+1) (arrival P u (k+1)) := by
  refine ⟨ordered P u (Nat.lt_succ_self _),(hear h P).mpr ⟨_,p,rfl⟩,?_⟩
  intro t l f v
  obtain ⟨i,_,rfl⟩ := (hear h P).mp v
  rcases Nat.lt_trichotomy i k with e|rfl|e
  · have := ordered P u e;omega
  · omega
  by_cases g : i=k+1
  · rw [g] at f;omega
  have := ordered P u (show k+1<i by omega);omega

include h in
theorem indexedPulse : Heard (atZero P u) k t ↔ Prior P u k ∧ t=arrival P u k := by
  constructor
  · intro x
    induction x with
    | first v => exact ⟨by intro i l;omega,v.unique (initial h P)⟩
    | @next k s t v y ih =>
      obtain ⟨i,g,e⟩ := (hear h P).mp y.2.1
      have w := y.1
      have m : k<i := by
        rcases Nat.lt_trichotomy i k with l|l|l
        · have := ordered P u l;omega
        · rw [l] at e;omega
        exact l
      have z : Prior P u (k+1) := fun j l => g _ (by omega)
      exact ⟨z,y.unique (by rw [ih.2];exact next h z)⟩
  rintro ⟨g,rfl⟩
  induction k with
  | zero => exact .first (initial h _)
  | succ k ih => exact .next (ih (fun j l => g j (by omega))) (next h g)

end Rule30.TrackChorus
