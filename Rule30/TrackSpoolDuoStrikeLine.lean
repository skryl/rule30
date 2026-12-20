import Rule30.TrackSpoolDuoStrike

/-! Name an arbitrary first-command slot by its source symbol
and local bit index. The altered carry traverses the whole
remaining strip. -/
namespace Rule30.TrackSpool.Duo.Strike
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q code Live)
open Quad.Cut (Changed Opposite extended prepended turned)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {α : Type} (a : Alphabet α) (r : Nat) (u : Sym α → Action)
  (q : Q) (l : List (Sym α)) (t : Sym α) (v : List (Sym α)) {i : Nat}

def spot (i : Nat) := width a r*l.length + panel (scan u q l) r (a.place t) i

theorem lengthAt (h : i<r) :
    spot a r u q l t i<width a r*(l++t::v).length := by
  have f := panelInside (scan u q l) h (a.inside t)
  have a₀ : width a r*l.length+width a r≤width a r*(l++t::v).length := by
    rw [←Nat.mul_succ]
    apply Nat.mul_le_mul_left
    simp
  unfold spot
  have w : 304*r*(a.B/2)<width a r := by unfold width;omega
  omega

theorem scanAppend : scan u q (l++t::v)=scan u (advance (u t) (scan u q l)) v := by
  induction l generalizing q with
  | nil => rfl
  | cons b l ih => rw [List.cons_append,scan,scan];exact ih _

theorem stripHit (h : i<r) :
    Changed true q (strip a r u (l++t::v)) (spot a r u q l t i)
      (scan u q (l++t::v)) := by
  let q' := scan u q l
  have d : panel q' r (a.place t) i<(unit a r u t).length := by
    rw [unitWidth,width]
    have := panelInside q' h (a.inside t)
    omega
  have b : Changed true q' (unit a r u t ++ strip a r u v) (panel q' r (a.place t) i)
      (scan u (advance (u t) q') v) := by
    apply extended (unitHit a u q' t h) d (act _ _ _ _ _)
    exact fun y f => ⟨_,through _ _ f,carryOut _ _ _ _ _⟩
  have y := prepended (carryOut a r u q l) b
  rw [total] at y
  rw [strip,List.flatMap_append,List.flatMap_cons,scanAppend]
  exact y

theorem atSlot {x : Row} {s : Nat} {z : Int} (g : Live x s z q (strip a r u (l++t::v))) :
    Live x s (finish a r z l.length) (scan u q l) (unit a r u t) := by
  rw [strip,List.flatMap_append,←strip,←strip] at g
  have k := Quad.jump g (carryOut a r u q l)
  rw [total] at k
  exact first k

theorem visible {x : Row} {s : Nat} {z : Int} (g : Live x s z q (strip a r u (l++t::v)))
    (h : i<r) :
    run x (s+1) (z-↑(spot a r u q l t i)+↑(s+1:Nat))=true := by
  have d := Middle.seen (atSlot a r u q l t v g) (a.inside t) h (scan u q l).lo true
  rw [decide_eq_true (And.intro rfl rfl),Bool.and_true] at d
  rw [Middle.tap,if_pos rfl,Middle.point,Quad.pairAt,Quad.unitAt,locate,finish] at d
  rw [←d]
  congr 1
  unfold spot panel position mark
  omega

end Rule30.TrackSpool.Duo.Strike
