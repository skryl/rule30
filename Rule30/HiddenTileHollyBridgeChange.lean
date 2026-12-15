import Rule30.HiddenTileHollyBridgeShadow

/-! All later alarm dates from one changed cell. The first lost
high depends on the value of an older symbol at this crossing. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Ivy.Fifo (Word)
open Fir (view)

def shift (f : Feed) (k : Nat) : Feed := fun j => f (k+j)
def wait (d : Bool) := if d then 4 else 1
def launchDate (ds : Word) (j : Nat) := drain ds+wait (digit ds j)

variable {x : Row} {a b d : Bool} {ds : Word} {t j k : Nat}

theorem shift.supply (f : Feed) (k : Nat) : Home.supply (shift f k) 0=Home.supply f k := by
  have e (n u : Nat) : build (shift f k) n u=build f (k+n) u := by
    induction u generalizing n with
    | zero => rfl
    | succ u ih => rw [build,build,ih,←Nat.add_assoc];rfl
  funext z
  rw [Home.supply,Home.supply,e,Nat.add_zero]

theorem shift.reg (a b : Bool) (ds : Word) (n k : Nat) :
    state (shift (feed ds) n) 0 (Bridge.reg a b ds n) k=Bridge.reg a b ds (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,Nat.zero_add,ih,←Nat.add_assoc,nextStep];rfl

theorem Loaded.later (g : Loaded x true true ds) (l : j<ds.length) :
    let d := digit ds j
    Aligned (changed x j (backTime j)) (shift (feed ds) (date j+1)) 0
      (reg d (!d) ds (date j+1)) := by
  dsimp only
  rw [Aligned,shift.supply]
  exact g.alternate l

theorem alteredTape (d : Bool) (ds : Word) (k : Nat) :
    source d (!d) ds k=[] ↔ drain ds+wait d≤k := by
  by_cases h : k<drain ds
  · rw [iff_false_intro (by omega : ¬drain ds+wait d≤k)]
    exact iff_false_intro (unspent _ _ h)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show drain ds≤k by omega)
  rw [empty,Nat.add_le_add_iff_left]
  cases d <;> simp [stops,wait]

theorem future (l : j<ds.length) : date j+1<launchDate ds j := by
  unfold launchDate drain date
  omega

theorem Loaded.edited (g : Loaded x true true ds) (l : j<ds.length) (t : Nat) :
    detector.fires (changed x j t) ↔ ∃k,launchDate ds j≤k ∧ t=Direct.date k := by
  by_cases h : t<backTime j
  · constructor
    · intro q
      have z : detector.fires (run x t) := by
        rw [fires] at q ⊢
        intro i low high
        rw [←g.shadow l (by omega) (by omega)]
        exact q i low high
      exact False.elim ((g.result.mp ⟨t,z⟩) ⟨rfl,rfl⟩)
    rintro ⟨k,u,rfl⟩
    have a := future l
    unfold Direct.date anchor backTime period at h
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show backTime j≤t by omega)
  rw [changed.later,(g.later l).detect]
  constructor
  · rintro ⟨k,rfl,q⟩
    rw [shift.reg,marked,alteredTape] at q
    exact ⟨date j+1+k,q,by unfold backTime Direct.date anchor period;omega⟩
  rintro ⟨k,q,e⟩
  have v := future l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show date j+1≤k by omega)
  refine ⟨s,by unfold backTime Direct.date anchor period at *;omega,?_⟩
  rw [shift.reg,marked,alteredTape]
  exact q

theorem Loaded.editedAt (g : Loaded x true true ds) (l : j<ds.length) (h : date j+1≤k) :
    let d := digit ds j
    let z := changed x j (156+period*k)
    ∃y,Packet z (Home.turn (feed ds k) y) (reg d (!d) ds k) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  dsimp only
  rw [Nat.mul_add,←Nat.add_assoc,←show backTime j=156+period*(date j+1) by rfl,changed.later]
  have q := (g.later l).stage u
  rw [shift.reg] at q
  exact ⟨_,q⟩

theorem Loaded.changedPulse (g : Loaded x true true ds) (l : j<ds.length) (h : date j+1≤k) :
    changed x j (156+mark k) sensor=false ↔ launchDate ds j≤k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mark,Nat.mul_add,←Nat.add_assoc,←Nat.add_assoc,
    ←show backTime j=156+period*(date j+1) by rfl,Nat.add_assoc,changed.later,
    ←show mark u=period*u+1291 by rfl,(g.later l).pulse,shift.reg]
  simp [marked,alteredTape,launchDate]

end Rule30.HiddenTile.Holly.Home.Bridge
