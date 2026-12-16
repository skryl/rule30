import Rule30.ForwardLoomSkeinRing
import Rule30.HiddenTileHollyNineSevenEdit

/-! A live run of any phase has the same periodic sensor column.
The all-zero orbit causes one missing high on every visit and
a corresponding start of each physical detector. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine

def dates (i : Phase) (t : Nat) := i=1 ∧ ∃n,t=stride*n+197544
def missing (t : Nat) := ∃n,t=stride*n+198030

variable {x y : Row} {i j : Phase}

theorem Ready.alarm (g : Ready x i) (t : Nat) :
    (found x t ↔ dates i t) ∧ (detector.fires (run x t) ↔ dates i t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨k,rfl,h⟩
    obtain ⟨m,e⟩ := (activeAt i k).mp h
    exact ⟨m,k/23,by unfold anchor period stride;omega⟩
  rintro ⟨h,n,rfl⟩
  exact ⟨23*n+16,by unfold stride anchor period;omega,
    (activeAt _ _).mpr ⟨h,by omega⟩⟩

theorem Ready.live (g : Ready x i) (e : i≠1) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  exact fun a => e a.1

theorem Ready.same (g : Ready x i) (h : Ready y j) (u : i=1 ↔ j=1) (t : Nat) :
    run x t sensor=run y t sensor := by
  apply Aligned.trace g h
  intro k _
  rw [activeAt,activeAt,u]

theorem Ready.periodic (g : Ready x i) (t : Nat) :
    run x (stride+t) sensor=run x t sensor := by
  rw [run_add]
  exact g.next.same g (zeroOnly i) t

theorem Ready.level (g : Ready x i) (n : Nat) :
    run x (stride*n+198030) sensor=decide (i≠1) := by
  have e : loop (23*n+16)=opcode 5 := by rw [loop,show (23*n+16)%23=16 by omega];rfl
  have a : active (loop (23*n+16)) (state loop 0 i (23*n+16)) ↔ i=1 := by
    rw [activeAt,show (23*n+16)%23=16 by omega];simp
  rw [show stride*n+198030=anchor (23*n+16)+486 by unfold stride anchor period;omega,
      Aligned.hears g _ _ (by decide),heard]
  have d : HiddenTile.Holly.cost (loop (23*n+16)).pre=5 := by rw [e];rfl
  have z : rhythm 5 486=true := by decide
  rw [d,z]
  by_cases l : i=1
  · rw [if_pos ⟨a.mpr l,rfl⟩,l];decide
  rw [if_neg (fun c => l (a.mp c.1)),decide_eq_true l]

theorem Ready.loss (g : Ready x 1) (h : Ready y j) (u : j≠1) (t : Nat) :
    run x t sensor≠run y t sensor ↔ missing t := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro l
    apply e
    apply Aligned.trace g h
    intro k d
    have v : k%23≠16 := fun a => l ⟨k/23,by unfold stride;unfold period at d;omega⟩
    rw [activeAt,activeAt]
    simp [v]
  rintro ⟨n,rfl⟩
  rw [g.level,h.level,decide_eq_true u]
  decide

end Rule30.ForwardLoom.Skein
