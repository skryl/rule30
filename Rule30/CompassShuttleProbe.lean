import Rule30.CompassShuttleEvent

/-!
The end search reads no survivor bit except the empty signal.
The final test reads no previous Rule 30 row at all.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle
open HeadPilot (q)
open Pulse (Word)
open Ring (row popAt)
open Queue (someUpTo anyBound)

def dockAt (a b c : Nat) :=
  decide (0<c) && decide (position (32*a) (32*b) (32*(a+b+c))=0)

theorem dockCheck (a b c : Nat) : dockAt a b c=true ↔ Dock a b c := by
  rw [dockAt,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨u,e⟩
    rw [first]
    unfold position at e
    (repeat' split at e) <;> omega
  intro g
  exact ⟨g.1,g.2.1⟩

def findAt : Nat → Row → Nat → Nat → Bool
  | 0, _, _, _ => false
  | n+1, x, k, t =>
    (popAt x k t && q.after x t 2) ||
    someUpTo t fun j => someUpTo t fun a =>
      popAt x j a && findAt n (q.after x a) k (t-a)

theorem findCheck {n t : Nat} (h : t<n) (j : Nat) (w : Word) (k : Nat) :
    findAt n (row j w) k t=true ↔ Find (row j w) k t := by
  induction n generalizing j w t with
  | zero => omega
  | succ n ih =>
    simp only [findAt,Bool.or_eq_true,Bool.and_eq_true,anyBound,Ring.popCheck]
    constructor
    · rintro (⟨v,z⟩|⟨i,_,a,u,g,v⟩)
      · exact .stop v z
      obtain ⟨_,f,r,p⟩ := Ring.bounded g
      rw [p,ih (by omega)] at v
      rw [←p] at v
      have := Find.more g v
      rwa [Nat.add_sub_of_le u] at this
    intro e
    cases e with
    | stop u z => exact .inl ⟨u,z⟩
    | @more _ i a _ u p g =>
      obtain ⟨_,f,r,z⟩ := Ring.bounded p
      refine .inr ⟨i,by omega,a,by omega,p,?_⟩
      rw [z,Nat.add_sub_cancel_left,ih (by omega)]
      rwa [←z]

theorem bound {j k t : Nat} {w : Word} (g : Find (row j w) k t) : k<t := by
  obtain ⟨_,h⟩ := found.mp g
  exact Ring.searchBound h

end Rule30.Rotor.Front.Pair.Compass.Shuttle
