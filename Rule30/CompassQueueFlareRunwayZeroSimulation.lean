import Rule30.CompassQueueFlareRunwayZeroRead

/-! A single-valued simulation across both programs and all numbers
of preceding zero pairs. No configuration is assigned to a tick
between a pair of successive raw commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
open Programs (Task nextTask layout)
open Prefix (End)

def history (b : Bool) (s : Tape) (m i : Nat) := run (start b s m) (ticks i)

def Early (c : Task) (x : Row) :=
  ∃ b s m i, i<2*m ∧ c=source b s m i ∧ x=history b s m i

def Rel (c : Task) (x : Row) := Early c x ∨ Programs.simulation.Rel c x

variable {b g : Bool} {s r : Tape} {m n i j : Nat} {c f : Task} {x : Row}

theorem payload (b : Bool) (s : Tape) :
    Programs.simulation.Rel (Programs.initial b (tape s)) (layout b s) := by
  have l : (tape s).length≤2 := by cases s <;> simp [tape]
  have e := Programs.initialized b _ l
  rwa [Programs.encoded,readBack] at e

theorem visit (b : Bool) (s : Tape) (m i : Nat) (l : i≤2*m) :
    Rel (source b s m i) (history b s m i) := by
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · exact .inl ⟨b,s,m,i,h,rfl,rfl⟩
  rw [history,start,restored,last]
  exact .inr (payload b s)

theorem finish (p : Rel c x) (h : Programs.marked c) : alarm.eventually x := by
  rcases p with ⟨b,s,m,i,l,rfl,rfl⟩|e
  · exact False.elim ((moves b s m l).2 h)
  exact Programs.simulation.finish e h

theorem advance (p : Rel c x) (h : ¬Programs.marked c) :
    ∃ t,0<t ∧ Rel (nextTask c) (run x t) ∧ ∀ u<t,¬alarm.fires (run x u) := by
  rcases p with ⟨b,s,m,i,l,rfl,rfl⟩|e
  · have a := later (show i<i+1 by omega)
    have d : ticks (i+1)≤ticks (2*m) := by
      rcases Nat.lt_or_eq_of_le l with w|w
      · exact Nat.le_of_lt (later w)
      rw [show i+1=2*m from w]
      exact Nat.le_refl _
    refine ⟨ticks (i+1)-ticks i,by omega,?_,?_⟩
    · rw [history,←run_add,Nat.add_sub_of_le (by omega),(moves b s m l).1]
      exact visit b s m (i+1) l
    intro u q
    rw [history,←run_add]
    exact before b s _ _ (by omega)
  obtain ⟨t,l,u,w⟩ := Programs.simulation.advance e h
  exact ⟨t,l,.inr u,w⟩

def simulation : Simulation nextTask Programs.marked alarm where
  Rel := Rel
  finish := finish
  advance := advance

theorem remaining (b : Bool) (s : Tape) (m i : Nat) (l : i<2*m) :
    run (history b s m i) (ticks (2*m)-ticks i)=layout b s := by
  rw [history,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (later l)),start,restored]

theorem distinguish (a : i<2*m) (h : j<2*n)
    (e : history b s m i=history g r n j) : b=g ∧ s=r ∧ m=n ∧ i=j := by
  have y : End (history b s m i) (78-↑(ticks (2*m))+↑(ticks i)) := atTime b s _ _
  have z : End (history g r n j) (78-↑(ticks (2*n))+↑(ticks j)) := atTime g r _ _
  rw [e] at y
  have q := y.unique z
  obtain ⟨d,rfl⟩ := timing a h (by omega)
  have v : m=n := by omega
  subst n
  have u : layout b s=layout g r := by
    rw [←remaining b s m i a,e,remaining g r m i h]
  have t := Programs.unique (t:=0) (u:=0) u
  exact ⟨t.1,t.2.1,rfl,rfl⟩

theorem apart (a : Early c x) (g : Programs.simulation.Rel f x) : False := by
  obtain ⟨b,s,m,i,l,rfl,rfl⟩ := a
  have h : End (history b s m i) (78-↑(ticks (2*m))+↑(ticks i)) := atTime b s _ _
  have e := later l
  cases f with
  | inl a =>
    obtain ⟨y,j,t,_,_,u⟩ := g
    rw [u] at h
    have v := h.unique (Edge.later (right y) t)
    omega
  | inr a =>
    obtain ⟨y,j,t,_,_,u⟩ := g
    rw [u] at h
    have v := h.unique (Edge.later (Live.right y) t)
    omega

theorem single (p : simulation.Rel c x) (q : simulation.Rel f x) : c=f := by
  rcases p with p|p <;> rcases q with q|q
  · obtain ⟨b,s,m,i,l,rfl,rfl⟩ := p
    obtain ⟨g,r,n,j,h,rfl,e⟩ := q
    obtain ⟨rfl,rfl,rfl,rfl⟩ := distinguish l h e
    rfl
  · exact False.elim (apart p q)
  · exact False.elim (apart q p)
  exact Programs.single p q

theorem init (b : Bool) (s : Tape) (m : Nat) :
    simulation.Rel (Programs.initial b (input s m)) (start b s m) := by
  rw [←first]
  exact visit b s m 0 (by omega)

theorem correct (b : Bool) (s : Tape) (m : Nat) :
    Halts nextTask Programs.marked (Programs.initial b (input s m)) ↔ alarm.eventually (start b s m) :=
  simulation.correct (init b s m)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
