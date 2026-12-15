import Rule30.HiddenTileAlderGuard
import Rule30.HiddenTileBirchContact

/-! The two operands meet on one row. An alternating stripe
on the left keeps the lower five detector cells fixed while the
upper eight cells read the comparison. -/
namespace Rule30.HiddenTile.Alder
open Restart (Bar edge gap)

def panel (b d : Bool) := 32*(Mast.fixed b 8%256)+(21+8*d.toNat)

def Gate (x : Row) (b d : Bool) :=
  Bar x 0 (edge 5000) (-6) ∧ Strip x (-5) 13 (panel b d)

variable {x : Row} {b d : Bool} {t w p : Nat}

theorem through (u : Bar x 0 (edge 5000) (-6))
    (h : Strip x (-5) w p) (l : t≤9) :
    Strip (run x t) (-5) (w-t) (Restart.advance p t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have v := u.move (by decide) t (-6) (by unfold edge gap;omega) (by decide)
    rw [Nat.zero_add] at v
    rw [Restart.advance,show w-(t+1)=w-t-1 by omega]
    exact Restart.pushStep (b:= -6) (ih (by omega)) v

theorem gateTest (u : Bar x 0 (edge 5000) (-6))
    (h : Strip x (-5) w p) (l : t≤9)
    (g : Restart.advance p t%2^min 8 (w-t)=208%2^min 8 (w-t) → 8≤w-t) :
    detector.fires (run x t) ↔ Restart.advance p t%2^min 8 (w-t)=208%2^min 8 (w-t) := by
  have v := through u h l
  have z : Strip (run x t) (-10) 5 21 := by
    intro i a
    have r := u.move (by decide) t (-10+↑i) (by unfold edge gap;omega) (by omega)
    rw [Nat.zero_add] at r
    exact r.trans ((show ∀ i : Fin 5,decide ((-10+↑i.val:Int)%2=0)=(21:Nat).testBit i.val
      by decide) ⟨i,a⟩)
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases a : i<min 8 (w-t)
    · rw [decide_eq_true a,Bool.true_and,Bool.true_and,←v i (by omega),
        show (-5:Int)+↑i= -10+↑(5+i:Nat) by omega,fires.mp e _ (by omega)]
      exact (show ∀ i : Fin 8,tag.testBit (5+i.val)=(208:Nat).testBit i.val
        by decide) ⟨i,by omega⟩
    rw [decide_eq_false a,Bool.false_and,Bool.false_and]
  intro e
  have c := g e
  rw [Nat.min_eq_left c,show 208%2^8=208 by decide] at e
  exact fires.mpr (Pace.join (j:= -5) (l:=5) (u:=21) z (v.trim c e) (by decide))

theorem Gate.report (h : Gate x b d) (l : t<9) :
    detector.fires (run x t) ↔ t=3 ∧ b≠d := by
  have z : ∀ b d : Bool,∀ i : Fin 9,
      (Restart.advance (panel b d) i.val%2^min 8 (13-i.val)=208%2^min 8 (13-i.val)) ↔
      i.val=3 ∧ b≠d := by decide +kernel
  have a : (Restart.advance (panel b d) t%2^min 8 (13-t)=208%2^min 8 (13-t)) ↔
      t=3 ∧ b≠d := z b d ⟨t,l⟩
  exact (gateTest h.1 h.2 (by omega) (fun p => by have g := a.mp p;omega)).trans a

theorem Gate.bits (h : Gate x b d) : x (-2)=d ∧ x 2=b ∧
    run x 2 2=(!b) ∧ run x 3 1=(b ^^ d) := by
  have e := through h.1 h.2 (t:=2) (by decide)
  have g := through h.1 h.2 (t:=3) (by decide)
  refine ⟨(h.2 3 (by decide)).trans ?_,(h.2 7 (by decide)).trans ?_,
    (e 7 (by decide)).trans ?_,(g 6 (by decide)).trans ?_⟩ <;>
      cases b <;> cases d <;> decide

theorem Gate.swap (h : Gate x b d) : Gate (Mast.flip x (-2)) b (!d) := by
  constructor
  · intro i l u
    rw [run,Mast.flip,if_neg (by omega)]
    exact h.1 i l u
  intro i l
  rw [Mast.flip,h.2 i l]
  exact (show ∀ b d : Bool,∀ i : Fin 13,
    (if (-5:Int)+↑i.val= -2 then !((panel b d).testBit i.val)
      else (panel b d).testBit i.val)=(panel b (!d)).testBit i.val by decide +kernel)
        b d ⟨i,l⟩

end Rule30.HiddenTile.Alder
