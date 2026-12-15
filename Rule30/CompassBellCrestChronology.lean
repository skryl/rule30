import Rule30.CompassBellCrestWalk

/-!
The stream from the chronological reader equals the schedule in
the specification, including all zero values on irrelevant ticks.
The equality continues through absorbing empty states.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Port.Signal (steps)

variable {B : Nat} {d w : Word} (s : Ready B d w) (p : Target)
include s

theorem Ready.opening (j : Nat) :
    (reader B d p w).scan (tick B p w j)=some (j,j+(steps p w j).length) := by
  induction j with
  | zero =>
    rw [steps,Nat.zero_add]
    exact (s.begin p).atEnd
  | succ j ih =>
    rw [steps]
    exact (travel _ j _ _ (s.ages p j) (s.ages p (j+1)) ih).atEnd

theorem Ready.between (j : Nat) :
    (reader B d p w).Segment (tick B p w j+1) (tick B p w (j+1)) (j+1)
      (j+1+(steps p w (j+1)).length) :=
  travel _ j _ _ (s.ages p j) (s.ages p (j+1)) (s.opening p j)

theorem Ready.exhaustive (t : Nat) :
    (reader B d p w).scan t=none ∨ ∃ j, t=tick B p w j := by
  suffices ∀ n, t<tick B p w n →
      (reader B d p w).scan t=none ∨ ∃ j, t=tick B p w j from
    this (t+1) (s.enoughTime p _)
  intro n h
  induction n with
  | zero => exact Or.inl ((s.begin p).quiet _ (Nat.zero_le _) h)
  | succ n ih =>
    rcases Nat.lt_trichotomy t (tick B p w n) with a|a|a
    · exact ih a
    · exact Or.inr ⟨n,a⟩
    exact Or.inl ((s.between p n).quiet _ a h)

theorem Ready.exact (t j n : Nat) :
    (reader B d p w).scan t=some (j,n) ↔ t=tick B p w j ∧ n=j+(steps p w j).length := by
  constructor
  · intro h
    rcases s.exhaustive p t with e|⟨i,rfl⟩
    · rw [e] at h;contradiction
    rw [s.opening,Option.some.injEq,Prod.mk.injEq] at h
    rw [←h.1,←h.2];exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact s.opening p j

theorem Ready.lookup (j : Nat) :
    wire B d p w (sent B d p w j)=reading B d p w j := by
  have g := s.enoughTime p j
  have e : Odometer.first (fun i => decide (sent B d p w i=sent B d p w j))
      (sent B d p w j)=j := by
    apply Tally.found (by unfold sent;omega)
    · simp
    intro i hi
    have f := s.ordered p hi
    simp only [decide_eq_false_iff_not]
    unfold sent at *
    omega
  simp only [wire,e,↓reduceIte]

theorem Ready.delivers : (reader B d p w).message=wire B d p w := by
  funext t
  rw [Reader.message,show (reader B d p w).data=d from rfl]
  by_cases early : t<delay d
  · rw [if_pos early]
    exact (idle p B d w t (fun i => by unfold sent;omega)).symm
  rw [if_neg early,Reader.issue]
  rcases s.exhaustive p (t-delay d) with e|⟨j,a⟩
  · rw [e]
    apply Eq.symm
    apply idle
    intro j h
    have f : t-delay d=tick B p w j := by unfold sent at h;omega
    rw [f,s.opening] at e
    contradiction
  have b : t=sent B d p w j := by unfold sent;omega
  rw [a,s.opening,b,s.lookup]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
