import Rule30.CyclicScanHornEncoreReturn

/-! The exact heartbeat persists through a mid-cycle change. Even a vertical window crossing the edit samples exactly the correct ordinary trace. The choice reaches the detector on the immediately following visit. -/
namespace Rule30.CyclicScan.Horn.Encore
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Refeed
set_option Elab.async false

def branchAt (p q r : Nat) (v w : Bool) (t : Nat) := if t<time p q r then v else w
def takeAt (p q r : Nat) (v w : Bool) (j : Nat) := if j≤turnAt p q r then v else w

variable {x : Row} {p q : Nat} {a : Bool}

theorem sensors (g : Ready x p q a true) (r : Nat) (u v w : Bool) (t : Nat) :
    let y := row p q (branchAt p q r v w t) true
    experiment x p q r u v w t sensor=run y t sensor ∧
    (detector.fires (experiment x p q r u v w t) ↔ detector.fires (run y t)) := by
  dsimp only
  rw [experiment,branchAt]
  split
  · exact Refeed.trace g (ready _ _ _ _) _ _
  exact (replaced g r u v w).sensors (ready _ _ _ _) (by omega)

theorem across (g : Ready x p q a true) (r : Nat) (u v w : Bool) (t d : Nat)
    (l : d<4096) :
    experiment x p q r u v w (t+d) sensor=
      run (row p q (branchAt p q r v w t) true) (t+d) sensor := by
  rw [(sensors g r u v w (t+d)).1]
  by_cases h : branchAt p q r v w (t+d)=branchAt p q r v w t
  · rw [h]
  have qn : t<time p q r ∧ time p q r≤t+d := by
    unfold branchAt at h
    split at h <;> split at h <;> first | contradiction | omega
  apply Ready.identical (ready _ _ _ _) (ready _ _ _ _)
  intro j s
  by_cases k : j≤turnAt p q r
  · unfold time tick period at *
    omega
  unfold time tick period at *
  omega

def vertical (x : Row) (p q r : Nat) (u v w : Bool) (t : Nat) :=
  ∀d,d<4096 → experiment x p q r u v w (t+d) sensor=beat 0 d

def emptyAt (p q r : Nat) (v w : Bool) (t : Nat) :=
  ∃j,late p q≤j ∧ t=tick j+952 ∧ takeAt p q r v w j=false

theorem alarm (g : Ready x p q a true) (r : Nat) (u v w : Bool) (t : Nat) :
    (vertical x p q r u v w t ↔ emptyAt p q r v w t) ∧
    (detector.fires (experiment x p q r u v w t) ↔ emptyAt p q r v w t) := by
  have d := ready p q (branchAt p q r v w t) true
  have z : vertical x p q r u v w t ↔ found (row p q (branchAt p q r v w t) true) t := by
    constructor
    · intro h i l
      rw [←across g r u v w t i l,h i l]
    intro h i l
    rw [across g r u v w t i l,h i l]
  rw [z,(sensors g r u v w t).2,(d.alarm t).1,(d.alarm t).2,and_self]
  simp only [signal,ended,show boundary p q true=late p q by rfl,emptyAt]
  apply exists_congr
  intro j
  have a (h : t=tick j+952) : branchAt p q r v w t=takeAt p q r v w j := by
    rw [branchAt,takeAt]
    simp only [show t<time p q r ↔ j≤turnAt p q r by unfold time tick period at *;omega]
  exact ⟨fun k => ⟨k.2.2,k.1,(a k.1).symm.trans k.2.1⟩,
    fun k => ⟨k.2.1,(a k.2.1).trans k.2.2,k.1⟩⟩

end Rule30.CyclicScan.Horn.Encore
