import Rule30.HiddenTileHollyBridgeFixedChange
import Rule30.HiddenTileHollySerialPulse

/-! All future sensor differences and the single final event
under the same pair of fixed backgrounds. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge.Fixed
open Ivy.Fifo (Word)
open Serial (segment finalDetector)

variable {ds : Word} {j r k : Nat}

theorem originalAt (l : j<ds.length) (r : Nat) :
    Serial.Loaded (run (board true true ds r) (backTime j))
      (segment (feed ds) (start j) (remaining ds j r)) (reg true true ds (start j)) := by
  have g := (ready true true ds r).after
  generalize board true true ds r=x at *
  rw [enough l r,segment.join] at g
  have v := g.split
  rw [segment.length,segment.eval,Nat.zero_add,orbit,←run_add] at v
  exact v

theorem unmarked (ds : Word) (j : Nat) (h : k≤remaining ds j r) :
    Serial.value (segment (feed ds) (start j) (remaining ds j r))
      (reg true true ds (start j)) k≠4 := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le h
  rw [Serial.value,e,segment.join]
  have q := @List.take_left Map (segment (feed ds) (start j) k)
    (segment (feed ds) (start j+k) m)
  rw [segment.length] at q
  have u (s : Nat) : state (feed ds) (start j) (reg true true ds (start j)) s=
      reg true true ds (start j+s) := by
    induction s with
    | zero => rfl
    | succ s ih => rw [state,ih,←Nat.add_assoc,nextStep]
  rw [q,segment.eval,u,ne_eq,marked]
  intro v
  exact ((sourceOutcome true true ds).mp ⟨_,v⟩) ⟨rfl,rfl⟩

theorem difference (l : j<ds.length) (r t : Nat) :
    changedRow ds j r t sensor≠run (board true true ds r) t sensor ↔
      ∃k,launchDate ds j≤k ∧ k≤n ds r ∧ t=156+mark k := by
  have a := future l
  by_cases h : t<backTime j
  · rw [shadow l (by omega : t≤backTime j) (by decide)]
    constructor
    · exact fun v => False.elim (v rfl)
    rintro ⟨k,u,_,e⟩
    unfold backTime period at h
    unfold mark period at e
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show backTime j≤t by omega)
  have z := enough l r
  have e := (restart l r).difference (originalAt l r) u
  rw [segment.length] at e
  rw [changedRow,changed.later,←show active ds j r=changed _ _ _ by rfl,
    run_add _ (backTime j),e]
  constructor
  · rintro ⟨k,b,rfl,q⟩
    exact ⟨_,(read _ _ b).mp (q.mpr (unmarked _ _ b)),by omega,
      by unfold backTime start mark period;omega⟩
  rintro ⟨k,p,q,h⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show start j≤k by unfold start;omega)
  have b : s≤remaining ds j r := by omega
  exact ⟨s,b,by unfold backTime start mark period at *;omega,
    iff_of_true ((read _ _ b).mpr p) (unmarked _ _ b)⟩

theorem finalAt (l : j<ds.length) (r t : Nat) :
    finalDetector.fires (changedRow ds j r t) ↔ t=Direct.date (n ds r) := by
  have v := future l
  have h : launchDate ds j≤n ds r := by
    unfold launchDate n wait
    split <;> omega
  by_cases p : t<backTime j
  · constructor
    · intro q
      have z : finalDetector.fires (run (board true true ds r) t) := by
        rw [Serial.firesFinal] at q ⊢
        intro i a b
        rw [←shadow l (by omega : t≤backTime j) (by omega : -790+i< -65)]
        exact q i a b
      exact False.elim (((final _ _ _ _ _).mp z).2 ⟨rfl,rfl⟩)
    intro q
    unfold Direct.date backTime anchor period at *
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show backTime j≤t by omega)
  have z := (restart l r).finalSpatial u
  rw [segment.length,segment.eval,stateAt,marked,alteredTape] at z
  rw [changedRow,changed.later,←show active ds j r=changed _ _ _ by rfl,z]
  have e := enough l r
  unfold launchDate at h
  unfold Direct.date backTime anchor period start at *
  omega

end Rule30.HiddenTile.Holly.Home.Bridge.Fixed
