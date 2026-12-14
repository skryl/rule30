import Rule30.CompassRingExtend

/-!
A finite three-entry table. The command uses three isolated raw
sites to select the entry and two single-cell readings to distinguish
fresh space, a final zero and a final one. It computes no phase.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)
open HeadPilot (q live)

structure Bank where
  first : Option Counts
  second : Option Counts
  third : Option Counts

def bank (r : Nat → Word) : Bank := ⟨table (r 0),table (r 1),table (r 2)⟩

def choose (d : Bank) (x : Row) :=
  if x 69 then d.first else if x 85 then d.second else if x 119 then d.third else none

def Event (d : Bank) (x : Row) (t : Nat) : Prop :=
  ∃ j a e, Pop x j a ∧ Write (q.after x a) (choose d x) e ∧ t=a+e

theorem physical (r : Nat → Word) (x : Row) : choose (bank r) x=table (output r x) := by
  rw [choose,output,bank]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem eventUnique {d : Bank} {x : Row} {t u : Nat}
    (h : Event d x t) (g : Event d x u) : t=u := by
  obtain ⟨_,_,_,a,b,rfl⟩ := h
  obtain ⟨_,_,_,c,e,rfl⟩ := g
  obtain ⟨_,rfl⟩ := unique a c
  rw [writeUnique b e]

theorem progress {d : Bank} {x : Row} {t : Nat} (h : Event d x t) :
    0<t ∧ x 2=false := by
  obtain ⟨_,_,_,a,_,rfl⟩ := h
  exact ⟨Nat.add_pos_left (popClock a) _,a.1⟩

theorem available (r : Nat → Word) (j : Nat) (b : Bool) (w : Word) :
    ∃ t, Event (bank r) (row j (b::w)) t ∧
      launch j (b::w)+t=launch (j+1) (w++(if b then r (j%3) else [])) := by
  obtain ⟨e,g,z⟩ := append (j+1) w (if b then r (j%3) else [])
  refine ⟨skip j b w+e,⟨j,skip j b w,e,pop ..,?_,rfl⟩,?_⟩
  · rw [afterPop,physical,selected]
    exact g
  rw [←Nat.add_assoc,(skipped ..).2.2,z]

theorem result {r : Nat → Word} {j t : Nat} {b : Bool} {w : Word}
    (h : Event (bank r) (row j (b::w)) t) :
    q.after (row j (b::w)) t=row (j+1) (w++(if b then r (j%3) else [])) := by
  obtain ⟨u,g,z⟩ := available r j b w
  rw [eventUnique h g,row,advance,z,row]

end Rule30.Rotor.Front.Pair.Compass.Ring
