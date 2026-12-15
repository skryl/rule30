import Rule30.HiddenTileRestartGrowth

/-!
After a successful tie, use an expanding alternating stripe as
the known upper boundary for another finite inverse. The boundary
moves right by one site per tick and stays inside the stripe
for the entire transition.
-/
namespace Rule30.HiddenTile.Restart
open Ruler (frame)

def gap (m : Nat) := 10+9*(m/2+10)
def edge (m : Nat) : Int := ↑m-11-↑(gap m)

structure Belt (x : Row) (t m : Nat) : Prop where
  first : Bar x t (edge m) (-22)
  second : Bar x (t+10) (edge m+10) (-4)

theorem margins (m : Nat) : m+40<gap m ∧ edge m≤ -51 := by
  unfold edge gap;omega

variable {x : Row} {t m : Nat}

theorem Belt.groups (h : Belt x t m) (r : Nat) (hr : r≤m/2+10) :
    Bar x (t+(10+9*r)) (edge m+↑(10+9*r)) (-4+2*↑r) := by
  induction r with
  | zero => simpa using h.second
  | succ r ih =>
    have z := (ih (by omega)).grow (by omega) (by unfold edge gap;omega)
    rw [show t+(10+9*r)+9=t+(10+9*(r+1)) by omega,
      show edge m+↑(10+9*r)+9=edge m+↑(10+9*(r+1)) by omega,
      show (-4:Int)+2*↑r+2= -4+2*↑(r+1) by omega] at z
    exact z

theorem Belt.covers (h : Belt x t m) (u : Nat) (hu : u≤gap m) :
    Bar x (t+u) (edge m+↑u) (edge m+↑u+8) := by
  by_cases a : u<10
  · exact fun i lo hi => h.first.move (by decide) u i lo (by have := margins m;omega)
  let r := (u-10)/9
  let s := (u-10)%9
  have g := (h.groups r (by unfold r gap at *;omega)).move (by omega) s
  rw [show t+(10+9*r)+s=t+u by unfold r s;omega,
    show edge m+↑(10+9*r)+↑s=edge m+↑u by unfold r s;omega] at g
  exact fun i lo hi => g i lo (by unfold r edge gap at *;omega)

theorem Belt.quiet (h : Belt x t m) (u : Nat) (lo : 10≤u) (hi : u+m≤gap m) :
    ¬Difference.detector.fires (run x (t+u)) := by
  have a := h.second.move (by decide) (u-10) (-5) (by unfold edge;omega) (by decide)
  rw [show t+10+(u-10)=t+u by omega] at a
  intro f
  have g := f ⟨6,by decide⟩
  exact Bool.false_ne_true (a.symm.trans g)

def tone (m t : Nat) : Nat := if (edge m+↑t)%2=0 then 341 else 170

theorem Belt.clock (h : Belt x t m) (u : Nat) (hu : u≤gap m) :
    Strip (frame x (t+u)) (edge m-↑t) 9 (tone m u) := by
  intro i hi
  rw [frame,show edge m-↑t+↑i+↑(t+u)=edge m+↑u+↑i by omega,
    h.covers u hu _ (by omega) (by omega),tone]
  have a : ∀ i : Fin 9, (341:Nat).testBit i.val=decide (i.val%2=0) ∧
      (170:Nat).testBit i.val=decide (i.val%2=1) := by decide +kernel
  obtain ⟨l,r⟩ := a ⟨i,hi⟩
  dsimp only at l r
  split
  · rw [l]
    by_cases e : i%2=0
    · rw [decide_eq_true e,decide_eq_true (by omega)]
    rw [decide_eq_false e,decide_eq_false (by omega)]
  rw [r]
  by_cases e : i%2=1
  · rw [decide_eq_true e,decide_eq_true (by omega)]
  rw [decide_eq_false e,decide_eq_false (by omega)]

end Rule30.HiddenTile.Restart
