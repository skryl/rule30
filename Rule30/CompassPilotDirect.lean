import Rule30.CompassPilotDates

/-!
A time-indexed report on the two exact encoders. On marked input
its first firing is at a date depending only on the tape length.
A report is an output of the calibrated moving controller.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)
open Queue (someUpTo anyBound)
open Plan (pilot)

def atTime (when : Nat → Nat) (out : Nat → Bool) (t : Nat) :=
  someUpTo t fun n => decide (when n=t) && out n

def ringTest (x : Row) := atTime ringDate fun n => light (controlR x n).scan

def queueTest (x : Row) :=
  atTime queueDate fun n => light (controlQ (Queue.panel pilot.prog) x n).scan

theorem increasing {when : Nat → Nat} (p : ∀ {i j}, i<j → when i<when j) (n : Nat) :
    n≤when n := by
  induction n with
  | zero => omega
  | succ n ih => exact Nat.lt_of_le_of_lt ih (p (Nat.lt_succ_self n : n<n+1))

theorem earliest {when : Nat → Nat} (p : ∀ {i j}, i<j → when i<when j)
    {out : Nat → Bool} {w : Word} (a : ∀ n, out n=true ↔ w.length≤n ∧ marked w) :
    (atTime when out (when w.length)=true ↔ marked w) ∧
      (∀ t, atTime when out t=true → when w.length≤t ∧ marked w) := by
  have q (t : Nat) (u : atTime when out t=true) : when w.length≤t ∧ marked w := by
    simp only [atTime,anyBound,Bool.and_eq_true,decide_eq_true_eq,a] at u
    obtain ⟨n,_,rfl,r,h⟩ := u
    refine ⟨?_,h⟩
    rcases Nat.eq_or_lt_of_le r with e|e
    · rw [e];exact Nat.le_refl _
    exact Nat.le_of_lt (p e)
  refine ⟨⟨fun g => (q _ g).2,?_⟩,q⟩
  intro h
  simp only [atTime,anyBound,Bool.and_eq_true,decide_eq_true_eq,a]
  exact ⟨w.length,increasing p _,rfl,Nat.le_refl _,h⟩

theorem firstRing (w : Word) :
    let test := ringTest (Ring.code.row w)
    (test (ringDate w.length)=true ↔ marked w) ∧
      ∀ t, test t=true → ringDate w.length≤t ∧ marked w :=
  earliest ringOrder (onRing w)

theorem firstQueue (w : Word) :
    let test := queueTest ((Queue.code pilot.prog).row w)
    (test (queueDate w.length)=true ↔ marked w) ∧
      ∀ t, test t=true → queueDate w.length≤t ∧ marked w :=
  earliest queueOrder (onQueue w)

theorem directRing (w : Word) :
    Halts CTS.next pilot.marked (CTS.initial pilot.prog w) ↔
      ∃ t, ringTest (Ring.code.row w) t=true :=
  ⟨fun h => ⟨_,(firstRing w).1.mpr h⟩,fun ⟨_,h⟩ => ((firstRing w).2 _ h).2⟩

theorem directQueue (w : Word) :
    Halts CTS.next pilot.marked (CTS.initial pilot.prog w) ↔
      ∃ t, queueTest ((Queue.code pilot.prog).row w) t=true :=
  ⟨fun h => ⟨_,(firstQueue w).1.mpr h⟩,fun ⟨_,h⟩ => ((firstQueue w).2 _ h).2⟩

end Rule30.Rotor.Front.Pair.Compass.Pilot
