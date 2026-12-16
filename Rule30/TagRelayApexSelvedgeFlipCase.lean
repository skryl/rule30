import Rule30.TagRelayApexSelvedgeFlipEcho

/-! A single zero-spin command on a finite board. Phase 11 loses
the sole alarm and phases 0, 4 and 13 acquire one. -/
namespace Rule30.TagRelay.Apex.Selvedge.Flip
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Beacon (Seen Fits found)
set_option Elab.async false

def sampleBoard (i : Nibble) := board [command 0] i
def edited (i : Nibble) := trial (sampleBoard i) [] 0

private theorem fits : ∀c,c∈plan [] 0 [] → Fits true c := by
  intro c h
  have e : c=command 0 := List.mem_singleton.mp h
  subst c
  intro x y i h
  exact Beacon.basic (wide:=true) (k:=0) (by decide) h

private theorem after (i : Nibble) (t : Nat) :
    Seen [command 0] i t ↔ (i=5 ∧ t=2109) ∨ (i=11 ∧ t=18801) := by
  by_cases l : t<16692
  · rw [Beacon.origin (c:=command 0) l]
    simp [show t≠18801 by omega]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 16692≤t by omega)
  rw [show 16692=(command 0).cost by rfl,Beacon.next (c:=command 0) (by decide),
    show (command 0).cost=16692 by rfl]
  have e : (command 0).state i=5 ↔ i=11 := by
    change turn 0 i=5 ↔ _
    rw [turn_zero,Apex.Flip.ordinary_five]
  simp [Seen,Sequence.size,Sequence.eval,e,show 16692+u≠2109 by omega,
    show 16692+u=18801 ↔ u=2109 by omega,and_comm]

theorem usual (i : Nibble) (dense : Bool) (t : Nat) :
    found true dense (sampleBoard i) t ↔ (i=5 ∧ t=2109) ∨ (i=11 ∧ t=18801) :=
  (Beacon.board fits _ _ _).trans (after i t)

theorem forced (i : Nibble) (dense : Bool) (t : Nat) :
    test dense (edited i) t ↔ (i=5 ∧ t=2109) ∨ ((i=0 ∨ i=4 ∨ i=13) ∧ t=18801) := by
  have g := detected (initial (plan [] 0 []) i) fits dense t
  change test dense (edited i) t ↔ if t<16692 then Seen [command 0] i t
      else Seen [] (Apex.Flip.alternate i) (t-16692) at g
  rw [g]
  split
  · rw [after]
    simp [show t≠18801 by omega]
  simp [Seen,Sequence.size,Sequence.eval,Apex.Flip.alternate_five,show t≠2109 by omega,
    show t-16692=2109 ↔ t=18801 by omega,and_comm]

theorem sole (i : Nibble) (t : Nat) :
    edited i t sensor≠run (sampleBoard i) t sensor ↔
      t=18807 ∧ (i=11 ∨ i=0 ∨ i=4 ∨ i=13) := by
  have e : marks (changed [] 0 i) (turn 0 i) ↔
      i=11 ∨ i=0 ∨ i=4 ∨ i=13 := by unfold marks;decide +revert +kernel
  have z := disagreement (initial (plan [] 0 []) i) (by simp) t
  rw [show edited i=trial (board (plan [] 0 []) i) [] 0 by rfl,
    show sampleBoard i=board (plan [] 0 []) i by rfl,z]
  simp [Sequence.eval,Sequence.size,show boundary [] 0=16692 by rfl,e]

end Rule30.TagRelay.Apex.Selvedge.Flip
