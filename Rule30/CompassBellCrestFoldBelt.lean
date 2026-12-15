import Rule30.CompassBellCrestFoldPacket

/-!
After resetting one cell, the alternating stripe has grown through
site -4 after 19 ticks. Recover the next record at its usual time
by using one fewer nine-tick stripe expansion.
-/
namespace Rule30.HiddenTile.Restart
open HiddenTile
open Ruler (frame)
structure LongBelt (x : Row) (t m : Nat) : Prop where
  first : Bar x t (edge m) (-22)
  second : Bar x (t+19) (edge m+19) (-4)

variable {x : Row} {t m : Nat}

theorem LongBelt.groups (h : LongBelt x t m) (r : Nat) (hr : r≤m/2+9) :
    Bar x (t+(19+9*r)) (edge m+↑(19+9*r)) (-4+2*↑r) := by
  induction r with
  | zero => simpa using h.second
  | succ r ih =>
    have z := (ih (by omega)).grow (by omega) (by unfold edge gap;omega)
    rw [show t+(19+9*r)+9=t+(19+9*(r+1)) by omega,
      show edge m+↑(19+9*r)+9=edge m+↑(19+9*(r+1)) by omega,
      show (-4:Int)+2*↑r+2= -4+2*↑(r+1) by omega] at z
    exact z

theorem LongBelt.covers (h : LongBelt x t m) (u : Nat) (hu : u≤gap m) :
    Bar x (t+u) (edge m+↑u) (edge m+↑u+8) := by
  by_cases a : u<19
  · exact fun i lo hi => h.first.move (by decide) u i lo (by have := margins m;omega)
  let r := (u-19)/9
  let s := (u-19)%9
  have g := (h.groups r (by unfold r gap at *;omega)).move (by omega) s
  rw [show t+(19+9*r)+s=t+u by unfold r s;omega,
    show edge m+↑(19+9*r)+↑s=edge m+↑u by unfold r s;omega] at g
  exact fun i lo hi => g i lo (by unfold r edge gap at *;omega)

theorem LongBelt.quiet (h : LongBelt x t m) (u : Nat) (lo : 19≤u) (hi : u+m≤gap m) :
    ¬Difference.detector.fires (run x (t+u)) := by
  have a := h.second.move (by decide) (u-19) (-5) (by unfold edge;omega) (by decide)
  rw [show t+19+(u-19)=t+u by omega] at a
  intro f
  have g := f ⟨6,by decide⟩
  exact Bool.false_ne_true (a.symm.trans g)

theorem LongBelt.clock (h : LongBelt x t m) (u : Nat) (hu : u≤gap m) :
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

variable {y : Row} {n goal p : Nat}

theorem LongBelt.matches (h : LongBelt x t m)
    (z : Strip (frame x (t+gap m)) (ray m t) m goal)
    (l : n≤m) (ok : verify m goal n p=true) :
    Strip (frame x (t+gap m-n)) (ray m t) m p ∧
    ∀ s, t+gap m-n≤s → s<t+gap m → ¬Difference.detector.fires (run x s) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.sub_zero]
    rw [verify,decide_eq_true_eq] at ok
    refine ⟨?_,fun _ _ _ => by omega⟩
    intro i hi
    rw [z i hi,←ok,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  | succ n ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨a,b⟩,c⟩ := ok
    obtain ⟨f,g⟩ := ih (by omega) c
    have len := margins m
    rw [show t+gap m-n=t+gap m-(n+1)+1 by omega] at f
    have w := h.clock (gap m-(n+1)) (by omega)
    rw [show t+(gap m-(n+1))=t+gap m-(n+1) by omega,
      show edge m-↑t=ray m t+↑m by unfold ray;omega,
      show tone m (gap m-(n+1))=(p >>> m)%512 by
        rw [a,tone];unfold edge
        split <;> split <;> first | rfl | omega] at w
    have u := backwards w f
    refine ⟨fun i hi => u i (by omega),?_⟩
    intro s lo hi
    by_cases e : t+gap m-n≤s
    · exact g s e hi
    rw [show s=t+gap m-(n+1) by omega,Difference.fires]
    intro bad
    have q := Difference.window u (by unfold ray edge;omega) (by unfold ray edge;omega) bad
    rw [show (-11-↑(t+gap m-(n+1))-ray m t).toNat=n+1 by unfold ray edge;omega] at q
    exact b q

theorem passage (h : LongBelt x t m) (a : Matches (run x (t+gap m)) y m)
    (s : Safe y m) (i : Nat) (lo : t+19≤i) (hi : i<t+gap m) :
    ¬Difference.detector.fires (run x i) := by
  by_cases early : i+m≤t+gap m
  · have z := h.quiet (i-t) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : t≤i)] at z
  obtain ⟨goal,p,w,ok⟩ := s
  have z : Strip (frame x (t+gap m)) (ray m t) m goal := by
    intro r hr
    rw [frame,show ray m t+↑r+↑(t+gap m)= -11+↑r by unfold ray edge;omega,
      a _ (by omega)]
    exact w r hr
  exact (h.matches z (Nat.le_refl _) ok).2 i (by omega) hi

end Rule30.HiddenTile.Restart
