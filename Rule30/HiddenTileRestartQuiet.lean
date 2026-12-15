import Rule30.HiddenTileRestartBelt

/-!
The last m ticks before a new comparison are the only part of the
transition where a false hit might be possible. A forward witness
certifies silence. A backwards uniqueness proof identifies that
witness in the actual autonomous orbit.
-/
namespace Rule30.HiddenTile.Restart
open Ruler (frame)

theorem backwards {x : Row} {t m p : Nat} {j : Int}
    (upper : Strip (frame x t) (j+↑m) 9 ((p >>> m)%512))
    (next : Strip (frame x (t+1)) j m (tick p)) :
    Strip (frame x t) j (m+9) p := by
  have high (i : Nat) (l : m≤i) (r : i<m+9) : frame x t (j+↑i)=p.testBit i := by
    have w := upper (i-m) (by omega)
    rw [show (512:Nat)=2^9 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (show i-m<9 by omega),Bool.true_and,show m+(i-m)=i by omega,
      show j+↑m+↑(i-m)=j+↑i by omega] at w
    exact w
  have down (r i : Nat) (hi : i<m+9) (l : m≤i+r) : frame x t (j+↑i)=p.testBit i := by
    induction r generalizing i with
    | zero => exact high i (by omega) hi
    | succ r ih =>
      by_cases e : m≤i
      · exact high i e hi
      have z := next i (by omega)
      rw [HiddenTile.advance,tick_bit,show j+↑i+1=j+↑(i+1) by omega,
        show j+↑i+2=j+↑(i+2) by omega,ih (i+1) (by omega) (by omega),
        ih (i+2) (by omega) (by omega),localRule,localRule] at z
      generalize (p.testBit (i+1) || p.testBit (i+2))=b at z
      cases b <;> simpa using z
  exact fun i hi => down m i hi (by omega)

def ray (m t : Nat) := edge m-↑t-↑m
def Matches (x y : Row) (m : Nat) := ∀ i : Int, i<↑m-11 → x i=y i
def Safe (y : Row) (m : Nat) :=
  ∃ goal p, Strip y (-11) m goal ∧ verify m goal m p=true

variable {x y : Row} {m n t goal p : Nat}

theorem Belt.matches (h : Belt x t m)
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

theorem transition (h : Belt x t m) (a : Matches (run x (t+gap m)) y m)
    (s : Safe y m) (i : Nat) (lo : t+10≤i) (hi : i<t+gap m) :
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
