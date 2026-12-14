import Rule30.CompassShuttleWrite

/-!
The original program lines now select a pair of constants, one
for fresh space and one for a reversal. Neither uses the last
surviving bit or an earlier band.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle
open Pulse (Word)
open Plan (Target)
open HeadPilot (q)
open Ring (Pop row)

structure Bank where
  first : Option Counts
  second : Option Counts
  third : Option Counts

def bank (r : Nat → Word) : Bank := ⟨table (r 0),table (r 1),table (r 2)⟩
def compile (p : Target) := bank (Ring.rules p)

def choose (d : Bank) (x : Row) :=
  if x 69 then d.first else if x 85 then d.second else if x 119 then d.third else none

def Event (d : Bank) (x : Row) (t : Nat) : Prop :=
  ∃ j a e, Pop x j a ∧ Write (q.after x a) (choose d x) e ∧ t=a+e

theorem physical (r : Nat → Word) (x : Row) :
    choose (bank r) x=table (Ring.output r x) := by
  rw [choose,Ring.output,bank]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem sameStep (j : Nat) (w : Word) (r : Nat → Word) (t : Nat) :
    Event (bank r) (row j w) t ↔ Ring.Event (Ring.bank r) (row j w) t := by
  constructor
  · rintro ⟨i,a,e,g,v,rfl⟩
    obtain ⟨_,_,_,z⟩ := Ring.bounded g
    refine ⟨_,_,_,g,?_,rfl⟩
    rw [z,physical,sameTime] at v
    rw [z,Ring.physical];exact v
  rintro ⟨i,a,e,g,v,rfl⟩
  obtain ⟨_,_,_,z⟩ := Ring.bounded g
  refine ⟨_,_,_,g,?_,rfl⟩
  rw [z,Ring.physical] at v
  rw [z,physical,sameTime];exact v

theorem eventUnique {d : Bank} {x : Row} {t u : Nat}
    (h : Event d x t) (g : Event d x u) : t=u := by
  obtain ⟨_,_,_,a,b,rfl⟩ := h
  obtain ⟨_,_,_,c,e,rfl⟩ := g
  obtain ⟨_,_,rfl⟩ := Ring.unique a c
  rw [deterministic b e]

theorem progress {d : Bank} {x : Row} {t : Nat} (h : Event d x t) : 0<t := by
  obtain ⟨_,_,_,a,_,rfl⟩ := h
  exact Nat.add_pos_left (Ring.popClock a) _

end Rule30.Rotor.Front.Pair.Compass.Shuttle
