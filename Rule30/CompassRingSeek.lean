import Rule30.CompassRingGrowth

/-!
Bounded checks for a proposed event time. As in Queue, the trial
time itself bounds the number of searches and all ray indices.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open HeadPilot (q)
open Pulse (Word)
open Queue (someUpTo anyBound)

def popAt (x : Row) (j t : Nat) :=
  !x 2 && q.clear (4*j) x && x (q.tap (4*j)) && q.firstAt x (q.clear (4*(j+1))) t

theorem popCheck (x : Row) (j t : Nat) : popAt x j t=true ↔ Pop x j t := by
  simp only [popAt,Bool.and_eq_true,Bool.not_eq_true',q.probe,Pop,Queue.Panel.touch,and_assoc]

theorem bounded {j i t : Nat} {w : Word} (h : Pop (row j w) i t) :
    i=j ∧ i<t ∧ ∃ v, q.after (row j w) t=row (j+1) v := by
  cases w with
  | nil => exact False.elim (noPop _ _ _ h)
  | cons b w =>
    obtain ⟨rfl,rfl⟩ := unique h (pop j b w)
    exact ⟨rfl,by have := bound h;omega,w,afterPop ..⟩

theorem searchBound {j k t : Nat} {w : Word} {b : Bool} (h : Search (row j w) k b t) :
    k<t := by
  by_cases z : w=[]
  · rw [z] at h
    have := nonempty h
    rw [empty] at this
    contradiction
  obtain ⟨u,c,rfl⟩ := final w z
  obtain ⟨rfl,_,e⟩ := reaches h
  obtain ⟨d,_,p,v⟩ := split j u c
  have a : 4*(j+u.length)<scale (j+u.length) := Nat.lt_two_pow_self
  rw [v [],weight] at e
  cases c <;> simp [Bool.toNat] at e <;> omega

def seek : Nat → Row → Nat → Bool → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, x, k, b, t =>
    (popAt x k t && q.after x t 2 && decide (b=x 142)) ||
    someUpTo t fun j => someUpTo t fun a =>
      popAt x j a && seek n (q.after x a) k b (t-a)

theorem seekCheck {n t : Nat} (h : t<n) (j : Nat) (w : Word) (k : Nat) (b : Bool) :
    seek n (row j w) k b t=true ↔ Search (row j w) k b t := by
  induction n generalizing j w t with
  | zero => omega
  | succ n ih =>
    simp only [seek,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,anyBound,popCheck]
    constructor
    · rintro (⟨⟨v,z⟩,rfl⟩|⟨i,_,a,u,g,v⟩)
      · exact .stop v z
      obtain ⟨_,f,r,rw⟩ := bounded g
      rw [rw,ih (by omega)] at v
      rw [←rw] at v
      have := Search.more g v
      rwa [Nat.add_sub_of_le u] at this
    intro e
    cases e with
    | stop u z => exact .inl ⟨⟨u,z⟩,rfl⟩
    | @more _ i a _ _ u p g =>
      obtain ⟨_,f,r,rw⟩ := bounded p
      refine .inr ⟨i,by omega,a,by omega,p,?_⟩
      rw [rw,Nat.add_sub_cancel_left,ih (by omega)]
      rwa [←rw]

end Rule30.Rotor.Front.Pair.Compass.Ring
