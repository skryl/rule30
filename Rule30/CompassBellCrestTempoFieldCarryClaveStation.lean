import Rule30.CompassBellCrestTempoFieldCarryClaveReceiver

/-! Exact first dates for a possibly infinite stream. The receiver also stays quiet between arbitrarily many suppressed or absent candidates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def Initial (s : Nat → Bool) (j : Nat) := (∀i,i<j → s i=false) ∧ s j=true

variable {r : Nat → Row} {s : Nat → Bool} {w : Word} {i j t : Nat} {d : Edits}

theorem Stream.ready (g : Stream r s) (h : Initial s j) :
    FirstFlag r (stamp j) ∧ firstBeat r (received j) :=
  ⟨((g j h.1).firstFlag).mpr h.2,((g j h.1).receive).mpr h.2⟩

theorem Stream.silent (g : Stream r s) (h : ∀i,s i=false) (t : Nat) :
    diagonal r t≠Siren.flag ∧ ¬beatLost r t := by
  have p := g t (fun i _ => h i)
  exact ⟨p.prior (by unfold stamp tick;omega),p.quiet (by unfold received stamp tick;omega)⟩

theorem leastHigh (h : ∃j,s j=true) : ∃j,Initial s j := by
  obtain ⟨j,a,p⟩ := least h
  exact ⟨j,fun i l => Bool.eq_false_iff.mpr (p i l),a⟩

theorem Stream.flag (g : Stream r s) (t : Nat) :
    FirstFlag r t ↔ ∃j,t=stamp j ∧ Initial s j := by
  constructor
  · intro a
    by_cases h : ∃j,s j=true
    · obtain ⟨j,q⟩ := leastHigh h
      have b := (g.ready q).1
      exact ⟨j,Nat.le_antisymm (Nat.le_of_not_gt (fun l => a.2 _ l b.1))
        (Nat.le_of_not_gt (fun l => b.2 _ l a.1)),q⟩
    have z (i : Nat) : s i=false := Bool.eq_false_iff.mpr (fun l => h ⟨i,l⟩)
    exact False.elim ((g.silent z t).1 a.1)
  rintro ⟨j,rfl,q⟩
  exact (g.ready q).1

theorem Stream.beat (g : Stream r s) (t : Nat) :
    firstBeat r t ↔ ∃j,t=received j ∧ Initial s j := by
  constructor
  · intro a
    by_cases h : ∃j,s j=true
    · obtain ⟨j,q⟩ := leastHigh h
      have b := (g.ready q).2
      exact ⟨j,Nat.le_antisymm (Nat.le_of_not_gt (fun l => a.2 _ l b.1))
        (Nat.le_of_not_gt (fun l => b.2 _ l a.1)),q⟩
    have z (i : Nat) : s i=false := Bool.eq_false_iff.mpr (fun l => h ⟨i,l⟩)
    exact False.elim ((g.silent z t).2 a.1)
  rintro ⟨j,rfl,q⟩
  exact (g.ready q).2

theorem Stream.receiver (g : Stream r s) (t : Nat) :
    FirstFlag r t ↔ firstBeat r (t+4) := by
  rw [g.flag,g.beat]
  simp only [received,Nat.add_right_cancel_iff]

theorem Stream.reach (g : Stream r s) :
    (∃j,s j=true) ↔ ∃t,beatLost r t := by
  constructor
  · intro h
    obtain ⟨j,q⟩ := leastHigh h
    exact ⟨_,(g.ready q).2.1⟩
  intro h
  obtain ⟨t,p⟩ := least h
  obtain ⟨j,_,q⟩ := (g.beat t).mp p
  exact ⟨j,q.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
