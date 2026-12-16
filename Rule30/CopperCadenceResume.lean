import Rule30.CopperCadenceAlignment

/-! Every real step of a resumed interpreter is preserved. Eventual triple recurrence means the short branch was selected or the resumed program halts. -/
namespace Rule30.Copper.Cadence
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat) (z : Word)

theorem later (j : Nat) :
    stateAt P n z false (startAt n z+j)=
      iterateSource CTS.next (Track.Latch.initial P (word z)) j := by
  change iterateSource CTS.next (start P n z false) _=_
  have h : iterateSource CTS.next (start P n z false) (startAt n z)=_ := resumed P n z
  rw [plus,h]

theorem joined (j : Nat) :
    Triple (start P n z false) (startAt n z+j) ↔
      Triple (Track.Latch.initial P (word z)) j := by
  have h (i : Nat) :
      High (start P n z false) (startAt n z+i) ↔
      High (Track.Latch.initial P (word z)) i := by
    change (stateAt P n z false _).tape.head?=some true ↔ _
    rw [later]
    rfl
  rw [Track.Triple,Track.Triple,Nat.add_assoc,Nat.add_assoc (startAt n z) j 20,h,h,h]

theorem continuation :
    (∃i,Triple (start P n z false) i) ↔
      ∃j,Triple (Track.Latch.initial P (word z)) j := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (onlyAfter P n z i e)
    exact ⟨j,(joined P n z _).mp e⟩
  rintro ⟨j,e⟩
  exact ⟨_,(joined P n z _).mpr e⟩

variable {P z} {H : Prop}

theorem ready (h : Emitter P (word z) H) (b : Bool) (j : Nat) :
    live (Chant.program P) (input n z b) j := by
  cases b
  · intro i g e
    have a : stateAt P n z false (startAt n z+j)=stateAt P n z false i := by
      unfold stateAt state
      conv => lhs;rw [show startAt n z+j=i+(startAt n z+j-i) by omega,plus]
      exact Siren.freeze (c:=stateAt P n z false i) e _
    apply h.ongoing j
    rw [←later P n z j,a]
    exact e
  exact Chant.liveAll P n true j

theorem outcome (h : Emitter P (word z) H) (b : Bool) :
    (∃i,Triple (start P n z b) i) ↔ b=true ∨ H := by
  cases b
  · rw [continuation,h.explicit]
    simp
  exact iff_of_true ⟨0,(Chant.triple P n true 0).mpr ⟨rfl,rfl⟩⟩ (Or.inl rfl)

theorem lock (h : Emitter P (word z) H) (b : Bool) :
    (∃j,∀i,Triple (start P n z b) (j+i) ↔ i%40=0) ↔ b=true ∨ H := by
  constructor
  · rintro ⟨j,e⟩
    exact (outcome n h b).mp ⟨_,(e 0).mpr rfl⟩
  cases b
  · rintro (c|g)
    · contradiction
    obtain ⟨j,u⟩ := h.stable g
    have v := (u 0).1
    rw [Nat.mul_zero,Nat.add_zero] at v
    refine ⟨startAt n z+j,fun i => ?_⟩
    rw [Nat.add_assoc,joined,Track.Triple,Track.High,Track.High,Track.High,
      Nat.add_assoc,Nat.add_assoc j i 20,plus,plus _ j (i+10),plus _ j (i+20),v]
    exact Track.Latch.triple_iff P i
  intro _
  exact ⟨0,fun i => by rw [Nat.zero_add];exact Track.Latch.triple_iff P i⟩

end Rule30.Copper.Cadence
