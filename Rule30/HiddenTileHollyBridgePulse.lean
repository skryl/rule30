import Rule30.HiddenTileHollyBridgeChange

/-! Clock equality at every tick before the first lost pulse and
at every non-pulse tick afterward. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Ivy.Fifo (Word)

variable {x : Row} {ds : Word} {j : Nat}

theorem Loaded.regular (g : Loaded x true true ds) (j : Nat) :
    Aligned (run x (backTime j)) (shift (feed ds) (date j+1)) 0 (reg true true ds (date j+1)) := by
  have v := g.after.after (date j+1)
  rw [Nat.zero_add] at v
  rw [Aligned,shift.supply,backTime,run_add]
  exact v

theorem Loaded.reference (g : Loaded x true true ds) (j t : Nat) :
    run x (backTime j+t) sensor=rhythm (shift (feed ds) (date j+1)) t := by
  rw [run_add]
  apply Decidable.byContradiction
  intro e
  have h := ((g.regular j).trace _).mp e
  rw [shift.reg,marked] at h
  have v : detector.eventually x :=
    ⟨_,(g.spatial _).mpr ⟨_,rfl,h.2⟩⟩
  exact (g.result.mp v) ⟨rfl,rfl⟩

theorem Loaded.difference (g : Loaded x true true ds) (l : j<ds.length) (t : Nat) :
    changed x j t sensor≠run x t sensor ↔
      ∃k,launchDate ds j≤k ∧ t=156+mark k := by
  have v := future l
  by_cases h : t<backTime j
  · rw [g.shadow l (by omega) (by decide)]
    constructor
    · exact fun a => False.elim (a rfl)
    rintro ⟨k,u,e⟩
    unfold backTime period at h
    unfold mark period at e
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show backTime j≤t by omega)
  rw [changed.later,g.reference,(g.later l).trace,shift.reg,marked,alteredTape]
  change _ ∧ launchDate ds j≤_ ↔ _
  constructor
  · rintro ⟨p,q⟩
    exact ⟨_,q,by unfold backTime mark period at *;omega⟩
  rintro ⟨k,p,q⟩
  unfold backTime mark period at *
  omega

theorem switched (ds : Word) :
    ∃x,Loaded x true true ds ∧ ¬detector.eventually x ∧ ∀j,j<ds.length →
      run x (editTime j) 2375=digit ds j ∧
      (∀t,detector.fires (changed x j t) ↔ ∃k,launchDate ds j≤k ∧ t=Direct.date k) ∧
      (∀t,changed x j t sensor≠run x t sensor ↔ ∃k,launchDate ds j≤k ∧ t=156+mark k) ∧
      ∀k,date j+1≤k →
        let d := digit ds j
        let z := changed x j (156+period*k)
        ∃y,Packet z (turn (feed ds k) y) (reg d (!d) ds k) := by
  obtain ⟨e,_,q⟩ := installation ds
  have g := q true true
  exact ⟨_,g,fun p => g.result.mp p ⟨rfl,rfl⟩,
    fun _ l => ⟨g.pin l,g.edited l,g.difference l,fun _ h => g.editedAt l h⟩⟩

end Rule30.HiddenTile.Holly.Home.Bridge
