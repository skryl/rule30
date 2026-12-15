import Rule30.HiddenTileHollyBridgeRead

/-! Infinite feedback. Fix any list of older blocks and install
both initial choices as literal sites 73 and 78. The same detector
works for all choices, block contents and block counts. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Ivy.Fifo (Word config)
open Queue (input)

def Loaded (x : Row) (a b : Bool) (ds : Word) :=
  Direct.Ready x (feed ds) (input (pins a b))

variable {x : Row} {a b : Bool} {ds : Word} {j k t : Nat}

theorem Loaded.after (g : Loaded x a b ds) :
    Aligned (run x 156) (feed ds) 0 (boot a b) := Direct.Ready.after g

theorem Loaded.turn (g : Loaded x a b ds) (k : Nat) :
    At (run x 156) a b ds k :=
  ⟨supply (feed ds) (k+1),g.after.stage k⟩

theorem Loaded.vertical (g : Loaded x a b ds) (t : Nat) :
    found x t ↔ ∃k,t=Direct.date k ∧ source a b ds k=[] := by
  by_cases h : t<156
  · constructor
    · exact fun q => False.elim (Direct.Ready.early g h q)
    rintro ⟨k,rfl,_⟩
    unfold Direct.date at h
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 156≤t by omega)
  have e : found x (156+s) ↔ found (run x 156) s := by
    simp only [found,Nat.add_assoc,run_add]
  rw [e,g.after.decode]
  apply exists_congr
  intro k
  rw [Direct.date,Nat.add_left_cancel_iff,←marked]
  rfl

theorem Loaded.spatial (g : Loaded x a b ds) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=Direct.date k ∧ source a b ds k=[] := by
  constructor
  · exact fun h => (g.vertical t).mp (confirmed h)
  rintro ⟨k,rfl,v⟩
  rw [Direct.date,run_add,g.after.detect]
  exact ⟨k,rfl,(marked a b ds k).mpr v⟩

theorem Loaded.alarms (g : Loaded x a b ds) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=Direct.date (drain ds+k) ∧ stops a b k=true := by
  rw [g.spatial]
  constructor
  · rintro ⟨j,rfl,q⟩
    have l : drain ds≤j := Nat.le_of_not_lt (fun z => unspent a b z q)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    exact ⟨k,rfl,(empty _ _ _ _).mp q⟩
  rintro ⟨k,rfl,q⟩
  exact ⟨_,rfl,(empty _ _ _ _).mpr q⟩

theorem Loaded.beat (g : Loaded x a b ds) (k : Nat) :
    run x (156+mark k) sensor=false ↔ source a b ds k=[] := by
  rw [run_add,g.after.pulse,←marked]
  simp [reg]

theorem Loaded.result (g : Loaded x a b ds) :
    detector.eventually x ↔ ¬(a=true ∧ b=true) := by
  constructor
  · rintro ⟨t,h⟩ ⟨rfl,rfl⟩
    obtain ⟨_,_,q⟩ := (g.alarms t).mp h
    simp [stops] at q
  intro h
  refine ⟨_,(g.alarms _).mpr ⟨4,rfl,?_⟩⟩
  cases a <;> cases b <;> simp_all [stops]

theorem Loaded.live (g : Loaded x true true ds) (t : Nat) :
    run x (156+period*drain ds+t+period*3) sensor=run x (156+period*drain ds+t) sensor := by
  let f : Feed := fun k => feed ds (drain ds+k)
  have r : Repeats f 0 3 := by
    refine ⟨by decide,fun j _ => ?_⟩
    rw [show f (j+3)=feed ds (drain ds+j+3) by unfold f;rw [Nat.add_assoc]]
    exact (cyclic ds).2 _ (by omega)
  have eq (j u : Nat) : build f j u=build (feed ds) (drain ds+j) u := by
    induction u generalizing j with
    | zero => rfl
    | succ u ih =>
      rw [build,build,ih,←Nat.add_assoc]
  have same : supply f 0=supply (feed ds) (drain ds) := by
    funext z
    rw [supply,supply,eq,Nat.add_zero]
  have p : Aligned (run x (156+period*drain ds)) f 0 (reg true true ds (drain ds)) := by
    have u := g.after.after (drain ds)
    rw [Nat.zero_add] at u
    rw [Aligned,same,run_add]
    exact u
  have e (j : Nat) :
      state f 0 (reg true true ds (drain ds)) j=reg true true ds (drain ds+j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [state,Nat.zero_add,ih,←Nat.add_assoc,nextStep]
  rw [Nat.add_assoc (156+period*drain ds),run_add,run_add _ (156+period*drain ds)]
  apply p.forever r
  intro k
  rw [e,ne_eq,marked,empty]
  simp [stops]

theorem installation (ds : Word) : ∃e : Encoding,Direct.Pins e ∧
    ∀a b,Loaded (e.row (pins a b)) a b ds := by
  obtain ⟨e,u,p⟩ := Direct.installation (cyclic ds)
  exact ⟨e,u,fun a b => p (pins a b)⟩

end Rule30.HiddenTile.Holly.Home.Bridge
