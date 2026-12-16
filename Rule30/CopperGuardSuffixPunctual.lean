import Rule30.CopperGuardSuffixTicket

/-!
Authentication only at apparent empties forces the monitor to strike
at the true absolute date. This also handles a zero-step stop.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open TrackSignal.Span (stride clock Walk Report Action)
open Queue.Binary (age)
open DoubleRelay.Bobbin
open TrackSignal (atRank table)
open TrackSignal.Span (picture)
open Queue.Flare.Focus.Path (live)

theorem once (g : Gate m) (r : Probe) (L : Layout) (w : Word) (t : Nat)
    (e : selected g r L w t=true) (p : ∀ i, selected g r L w i=true → i=t) :
    Strike (master (monitor g r) L) (entry (monitor g r) L w) (L.clock w+t) := by
  have a : issued g r L w t=some (state g L w t) := by
    rcases timing g r L w t with h|⟨i,l,v⟩
    · exact h
    exact (Nat.ne_of_lt l (p _ v)).elim
  constructor
  · rw [seeded]
    change issued g r L w t≠none
    rw [a]
    simp
  rw [Nat.add_assoc,seeded]
  change issued g r L w (t+1)=none
  unfold issued at *
  rw [watch,a,Option.some_bind]
  exact if_pos e

variable (g : Gate m) (P w : Word) (h : Authenticates g P (Weave.input w))

include h

theorem authentic (t : Nat) (e : selected g (probe P) (span P) (Weave.input w) t=true) :
    ∃ j, ticket P w j=true ∧ (span P).clock (Weave.input w)+t=stamp P j := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨l,v⟩ := (fired _ _ _).mp b
  obtain ⟨j,o⟩ := (h _ l v).mp a
  obtain ⟨f,u⟩ := (admitted _ _ _ _).mp ⟨o,v⟩
  obtain ⟨k,rfl⟩ := l
  rw [launch] at u
  have z := TrackSignal.Span.visible P (age 0 (Weave.input w)+k)
  change Center.Edge ((clock P).row _) _ at z
  rw [u] at z
  have r := TrackSignal.Span.exposed P z
  refine ⟨j,f,?_⟩
  change stride P*age 0 (Weave.input w)+stride P*k=stride P*age j []
  rw [←Nat.mul_add,r]

theorem occurs (j : Nat) (e : ticket P w j=true) :
    ∃ t, selected g (probe P) (span P) (Weave.input w) t=true := by
  obtain ⟨d,a⟩ := (admitted P w j _).mpr ⟨e,rfl⟩
  obtain ⟨k,v⟩ := scheduled P d
  rw [v] at d a
  have l := Nat.dvd_mul_right (stride P) k
  exact ⟨_,Bool.and_eq_true_iff.mpr ⟨(h _ l a).mpr ⟨j,d⟩,(fired P _ _).mpr ⟨l,a⟩⟩⟩

theorem punctual (j : Nat) (e : ticket P w j=true) :
    Strike (master (monitor g (probe P)) (span P))
      (entry (monitor g (probe P)) (span P) (Weave.input w)) (stamp P j) := by
  obtain ⟨t,v⟩ := occurs g P w h j e
  obtain ⟨k,f,u⟩ := authentic g P w h t v
  rw [unique _ _ f e] at u
  rw [←u]
  apply once _ _ _ _ t v
  intro i y
  obtain ⟨l,b,d⟩ := authentic g P w h i y
  rw [unique _ _ b e] at d
  omega

end Rule30.Copper.GuardSuffix
