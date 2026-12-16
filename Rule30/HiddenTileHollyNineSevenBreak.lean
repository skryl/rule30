import Rule30.HiddenTileHollyNineSevenEdit

/-! Exact alarm timing for the separate one-cell experiment,
including windows that cross the intervention. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Seven

def haltedAt (n t : Nat) := ∃k,5≤k ∧ t=startTime n+(36861*k+952)
def missingAt (n t : Nat) := ∃k,5≤k ∧ t=startTime n+(36861*k+1438)

variable {x y : Row} {n t : Nat}

theorem live (g : Loaded x (seed 7)) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  have a := g.alarm (valid _) t
  rw [a.1,a.2,and_self]
  rintro ⟨k,_,e⟩
  exact runs 7 (by decide) k e

theorem broken (g : Loaded y (seed 5)) (t : Nat) :
    (found y t ↔ ∃k,5≤k ∧ t=36861*k+952) ∧
    (detector.fires (run y t) ↔ ∃k,5≤k ∧ t=36861*k+952) := by
  have a := g.alarm (valid _) t
  rw [a.1,a.2,and_self,alarm]
  simp only [classified,show limit 5=5 by decide,show 5<8 by decide,true_and,and_comm]

def control : Row := place (supply feed 0) 5
theorem control.ready : Loaded control (seed 5) := by
  rw [Loaded,identified]
  exact initial _ _ _

theorem Loaded.effect (g : Loaded x (seed 7)) (n t : Nat) :
    changed x n t sensor≠run x t sensor ↔ missingAt n t := by
  by_cases e : t<startTime n
  · rw [changed,if_pos (by unfold editTime;omega)]
    exact iff_of_false (by simp) (by rintro ⟨_,_,_⟩;omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [g.branches control.ready,run_add,control.ready.losses (g.lap n) (by decide),
    show limit 5=5 by decide,missingAt]
  constructor
  · rintro ⟨k,z,_,b⟩
    exact ⟨k,b,by omega⟩
  rintro ⟨k,z,b⟩
  exact ⟨k,by omega,by decide,z⟩

theorem Loaded.vertical (g : Loaded x (seed 7)) (n t : Nat) :
    alternate x n t ↔ haltedAt n t := by
  by_cases e : t<startTime n
  · apply iff_of_false _ (by rintro ⟨_,_,_⟩;omega)
    intro h
    apply (live g t).1
    intro u l
    have a := h u l
    rwa [changed,if_pos (by unfold editTime;omega)] at a
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have a : alternate x n (startTime n+s) ↔ found control s := by
    unfold alternate found
    simp only [Nat.add_assoc,g.branches control.ready]
  rw [a,(broken control.ready s).1,haltedAt]
  constructor <;> rintro ⟨k,l,u⟩ <;> exact ⟨k,l,by omega⟩

theorem Loaded.spatial (g : Loaded x (seed 7)) (n t : Nat) :
    detector.fires (changed x n t) ↔ haltedAt n t := by
  by_cases e : t<editTime n
  · rw [changed,if_pos e]
    exact iff_of_false (live g t).2 (by rintro ⟨_,_,_⟩;unfold editTime at e;omega)
  have a : Aligned (run control 36861) feed 3 0 := Aligned.after control.ready 3
  rw [changed,if_neg e,commonDetector (g.head n).2 a,←run_add,(broken control.ready _).2,
    haltedAt]
  unfold editTime at *
  constructor
  · rintro ⟨k,l,u⟩
    exact ⟨k,l,by omega⟩
  rintro ⟨k,l,u⟩
  exact ⟨k,l,by omega⟩

end Rule30.HiddenTile.Holly.Home.Nine.Seven
