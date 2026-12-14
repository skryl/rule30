import Rule30.Plan.Pass
import Rule30.Edges

/-!
Cook's observable for Rule 110 (A Concrete View of Rule 110
Computation, §1) is a fixed word somewhere in a row or a fixed
time word at some cell. The origin is existential in both cases.
This file specifies that criterion for Rule 30. It assumes no
universal machine construction or undecidability result.
-/

namespace Rule30.Cook

inductive Axis where
  | space
  | time

structure Marker where
  axis : Axis
  word : List Bool
  nonempty : word ≠ []

namespace Marker

variable (m : Marker)

def dt (k : Fin m.word.length) := match m.axis with
  | .space => 0
  | .time => k.val

def dx (k : Fin m.word.length) := match m.axis with
  | .space => k.val
  | .time => 0

def observes (v : Nat → Int → Bool) : Prop :=
  ∀ k : Fin m.word.length, v (m.dt k) (m.dx k) = m.word.get k

def present (x : Row) (t : Nat) (i : Int) : Prop :=
  m.observes (fun u j => run x (t+u) (i+j))

def fires (x : Row) : Prop := ∃ i, m.present x 0 i

def eventually (x : Row) : Prop := ∃ t i, m.present x t i

theorem space (w : List Bool) (h : w≠[]) (x : Row) (t : Nat) (i : Int) :
    (Marker.mk .space w h).present x t i ↔
    ∀ k : Fin w.length, run x t (i+k.val)=w.get k := by rfl

theorem time (w : List Bool) (h : w≠[]) (x : Row) (t : Nat) (i : Int) :
    (Marker.mk .time w h).present x t i ↔
    ∀ k : Fin w.length, run x (t+k.val) i=w.get k := by
  simp only [present,observes,dt,dx,Int.ofNat_zero,Int.add_zero]

theorem later (x : Row) (t u : Nat) (i : Int) :
    m.present x (t+u) i ↔ m.present (run x t) u i := by
  simp only [present,observes,Nat.add_assoc,run_add]

theorem now (x : Row) (t : Nat) :
    m.fires (run x t) ↔ ∃ i, m.present x t i := by
  unfold fires
  exact exists_congr fun i => (m.later x t 0 i).symm

theorem seen (x : Row) :
    m.eventually x ↔ ∃ t, m.fires (run x t) :=
  exists_congr fun t => (m.now x t).symm

theorem short (k : Fin m.word.length) : m.dt k + m.dx k < m.word.length := by
  cases m with
  | mk a w h =>
    cases a <;> simp only [dt,dx,Nat.zero_add,Nat.add_zero] <;> exact k.isLt

end Marker

/-- A sufficient certificate. Alarm times denote the first sample of
the word, including when the remaining samples cross a step boundary.
There is no upper bound on the time of the first alarm. -/
structure Simulation {C : Type} (next : C → C) (done : C → Prop) (m : Marker) where
  Rel : C → Row → Prop
  finish : ∀ {c x}, Rel c x → done c → m.eventually x
  advance : ∀ {c x}, Rel c x → ¬done c →
    ∃ k : Nat, 0<k ∧ Rel (next c) (run x k) ∧ ∀ j<k, ¬m.fires (run x j)

theorem Simulation.correct {C : Type} {next : C → C} {done : C → Prop}
    {m : Marker} (s : Simulation next done m) {c : C} {x : Row} (h : s.Rel c x) :
    Halts next done c ↔ m.eventually x := by
  rw [m.seen]
  constructor
  · rintro ⟨n,a⟩
    induction n generalizing c x with
    | zero => exact (m.seen x).mp (s.finish h a)
    | succ n ih =>
      by_cases b : done c
      · exact (m.seen x).mp (s.finish h b)
      obtain ⟨k,_,e,_⟩ := s.advance h b
      obtain ⟨t,f⟩ := ih e a
      exact ⟨k+t,by rwa [run_add]⟩
  rintro ⟨t,a⟩
  induction t using Nat.strongRecOn generalizing c x with
  | ind t ih =>
    by_cases b : done c
    · exact ⟨0,b⟩
    obtain ⟨k,p,e,f⟩ := s.advance h b
    have u : k≤t := Nat.le_of_not_gt fun lt => f t lt a
    obtain ⟨n,g⟩ := ih (t-k) (by omega) e (by rwa [←run_add,Nat.add_sub_of_le u])
    exact ⟨n+1,g⟩

/-- Pass-based special case. The source universality theorem, effective
encoding and recovery of source states remain obligations of the user
of this lemma. -/
theorem pass {p : Plan.Target} {m : Marker}
    (s : Simulation p.advance p.reports m) (w : List Bool) (x : Row)
    (h : s.Rel (p.start w) x) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ m.eventually x := by
  rw [←p.source_start,p.reach_iff]
  exact s.correct h

end Rule30.Cook
