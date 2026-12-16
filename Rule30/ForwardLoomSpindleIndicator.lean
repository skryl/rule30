import Rule30.ForwardLoomSpindleBuffer

/-! The live 11 reference and every positive run differ on the
single sensor exactly at the missing highs. The reference repeats
after two pair shifts, with no information about the future output. -/
namespace Rule30.ForwardLoom.Spindle.Nand
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)
open Bobbin (source stride)
open Bobbin.Logic (pair)

variable {x y : Row} {a b : Bool}

def missing (a b : Bool) (t : Nat) :=
  ∃k,t=stride*k+1438 ∧ line source (pair a b) (5*k)=[]

theorem Loaded.level (g : Loaded x a b) (k : Nat) (l : 2≤k) :
    run x (stride*k+1438) sensor=decide (value a b k≠4) := by
  have e : active (control (7*k)) (state control 0 (code (pending a b)) (7*k)) ↔
      value a b k=4 := by rw [computed,tests]
  have h : HiddenTile.Holly.cost (control (7*k)).pre=5 := by
    rw [control,stage,show 7*k/7=k by omega,show 7*k%7=0 by omega,if_neg (by omega)]
    rfl
  rw [show stride*k+1438=anchor (7*k)+486 by unfold stride anchor period;omega,
      Aligned.hears g _ _ (by decide),heard,h,show rhythm 5 486=true by decide]
  by_cases u : value a b k=4
  · rw [if_pos ⟨e.mpr u,rfl⟩,u];decide
  rw [if_neg (fun z => u (e.mp z.1)),decide_eq_true u]

theorem Loaded.loss (g : Loaded x a b) (h : Loaded y true true) (t : Nat) :
    run x t sensor≠run y t sensor ↔ missing a b t := by
  constructor
  · intro u
    apply Classical.byContradiction
    intro l
    apply u
    apply Aligned.trace g h
    intro n z
    rw [selected,selected]
    apply iff_of_false
    · rintro ⟨k,rfl,e⟩
      exact l ⟨k,by unfold stride;unfold period at z;omega,e⟩
    rintro ⟨k,_,e⟩
    exact Bobbin.Logic.forever _ e
  rintro ⟨k,rfl,u⟩
  have l : 2≤k := by
    have := ((outcome _ _ _).mp u).2
    unfold due at this
    omega
  have v : value true true k≠4 := fun z => Bobbin.Logic.forever _ ((vacant _ _ _).mp z)
  rw [g.level k l,h.level k l,(vacant _ _ _).mpr u,decide_eq_true v]
  decide

end Rule30.ForwardLoom.Spindle.Nand
