import Rule30.CompassQueuePop

/-!
Repeating the same pop detector until the first empty observation
locates the end ray. No tape length or number of stages is provided.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Panel
open Pulse (Word)
variable (q : Panel)

inductive Search (q : Panel) : Row → Nat → Nat → Prop
  | stop {x j t} : q.Pop x j none t → Search q x j t
  | more {x j b t k u} : q.Pop x j (some b) t → Search q (q.after x t) k u →
      Search q x k (t+u)

theorem ends (j : Nat) : launch j []+skip j false=2^(j+2) := by
  rw [vacant,skip,if_neg (by decide),←Nat.add_assoc,repeated,repeated]

theorem search (j : Nat) (w : Word) :
    ∃ t, q.Search (q.deck j w) (limit j w) t ∧ launch j w+t=2^(limit j w+2) := by
  induction w generalizing j with
  | nil => exact ⟨_,.stop (q.endMark j),ends j⟩
  | cons b w ih =>
    obtain ⟨t,a,e⟩ := ih (j+3)
    rw [consLimit]
    refine ⟨skip j b+t,.more (q.symbol j b w) ?_,?_⟩
    · rwa [q.advance]
    rw [←Nat.add_assoc,pop,e]

theorem measured {j k t : Nat} {w : Word} (h : q.Search (q.deck j w) k t) :
    k=limit j w ∧ launch j w+t=2^(k+2) := by
  induction w generalizing j t with
  | nil =>
    cases h with
    | stop a =>
      obtain ⟨rfl,_,rfl⟩ := q.uniquePop a (q.endMark j)
      exact ⟨rfl,ends _⟩
    | more a _ =>
      have := (q.uniquePop a (q.endMark j)).2.1
      contradiction
  | cons b w ih =>
    cases h with
    | stop a =>
      have := (q.uniquePop a (q.symbol j b w)).2.1
      contradiction
    | more a c =>
      obtain ⟨_,_,rfl⟩ := q.uniquePop a (q.symbol j b w)
      rw [q.advance] at c
      rw [consLimit,←Nat.add_assoc,pop]
      exact ih c

theorem landed {j k t : Nat} {w : Word} (h : q.Search (q.deck j w) k t) :
    q.after (q.deck j w) t=q.stream (2^(k+2)) := by
  rw [deck,q.clock,(q.measured h).2]

end Rule30.Rotor.Front.Pair.Compass.Queue.Panel
