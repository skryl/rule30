import Rule30.CyclicScanEightPath

/-! After three sweeps, every further sweep contains a generated 11 immediately followed by a generated 01. Thus a carry-sensitive target and its controlling bit are replenished without any gate or time budget. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

namespace Grow


abbrev fire : Cell := (true,true)
abbrev target : Cell := (false,true)

theorem firstPair (z : Cell) (w : Tape) :
    ∃u v,(walk table true (z::w)).2=u++fire::target::v := by
  rw [opening,expose,List.cons_append,List.cons_append,List.cons_append]
  exact ⟨[mask true z],_,rfl⟩

theorem reserve (q : Bool) (w : Tape) (h : 2≤count w) :
    ∃u v,(walk table q w).2=u++fire::target::v := by
  induction w generalizing q with
  | nil => simp [count] at h
  | cons z w ih =>
    cases q with
    | true => exact firstPair _ _
    | false =>
      have f : ∃u v,(walk table (false ^^ active z) w).2=u++fire::target::v := by
        rw [count] at h
        cases e : active z with
        | true =>
          cases w with
          | nil => simp [count,e] at h
          | cons y w => exact firstPair _ _
        | false => exact ih _ (by simp [e] at h; exact h)
      obtain ⟨u,v,t⟩ := f
      refine ⟨block false z++u,v,?_⟩
      rw [opening,t,List.append_assoc]

theorem abundant (s : State) (h : s.2≠[]) (n : Nat) :
    ∃u v,(orbit s (n+3)).2=u++fire::target::v := by
  rw [orbit,step]
  apply reserve
  have f : 0<(orbit s n).2.length :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) (List.length_pos_iff.mpr h))
      (growth s n)
  have a := (law s n).1
  apply Nat.le_trans _ (law s (n+1)).2.1
  omega

theorem repeated (b : Bool) (s : State) (h : s.2≠[]) (n : Nat) :
    ∃u v,(orbit s (n+3)).2=u++fire::target::v ∧
      Motion.Reads machine b s (index b s (n+3) u) true ∧
      Motion.Reads machine b s (index b s (n+4) (descendants s (n+3) u fire))
        (!(incoming s (n+3) u)) := by
  obtain ⟨u,v,a⟩ := abundant s h n
  refine ⟨u,v,a,?_⟩
  have e (q : Bool) : (((q ^^ active fire) ^^ target.1) && target.2)=(!q) :=
    by cases q <;> rfl
  have w := crossed a b
  rw [e] at w
  exact w

end Grow

end Rule30.CyclicScan.Coupled
