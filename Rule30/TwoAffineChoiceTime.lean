import Rule30.TwoAffineChoice
import Rule30.TwoAffineTime

/-! An exact signed counter comparison on arbitrary inputs. Swapping
one label changes the update, then changes the first alarm date. -/
namespace Rule30.Two.Affine
set_option Elab.async false

namespace Choice
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open PairTest (watch clear)

abbrev after (c : Config (Fin 13)) := iterateSource (step source) c

theorem sign (x y : Nat) :
    after (start 0 x y) 2=⟨4,x,y+2⟩ ∧ after (start 1 x y) 2=⟨5,x,y⟩ :=
  ⟨rfl,rfl⟩

theorem loop (x y : Nat) :
    after (start 0 x y) 6=start (if x=0 then 1 else 0) (x-1) (y-1) := by
  cases x <;> cases y <;> simp [after,iterateSource,step,start,source]

theorem reset (x : Nat) : after (start 1 x 0) 6=start 0 (x-1) 0 := by
  cases x <;> simp [after,iterateSource,step,start,source]

theorem exit (x y : Nat) : after (start 1 x (y+1)) 3=⟨12,x,y⟩ := rfl

theorem early (x y n : Nat) (h : n<6) : ¬stopped source (after (start 0 x y) n) := by
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases y <;> simp [after,iterateSource,stopped,step,start,source]

theorem early_zero (x n : Nat) (h : n<6) : ¬stopped source (after (start 1 x 0) n) := by
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [after,iterateSource,stopped,step,start,source]

theorem early_pos (x y n : Nat) (h : n<3) : ¬stopped source (after (start 1 x (y+1)) n) := by
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
  all_goals simp [after,iterateSource,stopped,step,start,source]

theorem after_add (c : Config (Fin 13)) (a b : Nat) :
    after c (a+b)=after (after c a) b := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add];exact ih (step source c)

theorem outcome (q : State) (e : q≠2) (x y n : Nat) :
    stopped source (after (start q x y) n) ↔
    if q=1 then 0<y ∧ 3≤n else x+1<y ∧ 6*(x+1)+3≤n := by
  induction n using Nat.strongRecOn generalizing q x y with
  | ind n ih =>
    rcases ((show ∀ r : State, r≠2 → r=0 ∨ r=1 by decide) q e) with rfl|rfl
    · rw [if_neg (by decide : (0:State)≠1)]
      by_cases h : n<6
      · exact iff_of_false (early _ _ _ h) (by omega)
      rw [show n=6+(n-6) by omega,after_add,loop,ih _ (by omega) _ (by split <;> decide)]
      split <;> simp <;> omega
    rw [if_pos rfl]
    cases y with
    | zero =>
      by_cases h : n<6
      · exact iff_of_false (early_zero _ _ h) (by omega)
      rw [show n=6+(n-6) by omega,after_add,reset,ih _ (by omega) _ (by decide)]
      simp
    | succ y =>
      by_cases h : n<3
      · exact iff_of_false (early_pos _ _ _ h) (by omega)
      rw [show n=3+(n-3) by omega,after_add,exit]
      have a : stopped source ⟨12,x,y⟩ := rfl
      exact iff_of_true (by unfold after;rw [Two.fixed a];exact a) (by omega)

theorem dates (x y t : Nat) :
    let u := input 1 x y
    ((∃ j≤t, watch.fires (run u j)) ↔ 0<y ∧ 27876≤t) ∧
    ((∃ j≤t, watch.fires (run (clear u) j)) ↔
      x+1<y ∧ 55752*(x+1)+27876≤t) := by
  have a : Rel source (d:=5) plan (start 1 x y) (input 1 x y) := realizes 1 (by decide) x y
  have b : Rel source (d:=5) plan (start 0 x y) (clear (input 1 x y)) := (switch x y).2
  dsimp only
  rw [a.by_tick valid,b.by_tick valid]
  change (stopped source (after (start 1 x y) _) ↔ _) ∧
    (stopped source (after (start 0 x y) _) ↔ _)
  rw [outcome 1 (by decide),outcome 0 (by decide),if_pos rfl,if_neg (by decide : (0:State)≠1)]
  omega

theorem intervention (x y : Nat) (h : 0<y) (k : y≤x+1) :
    let u := input 1 x y
    (∀ j, clear u j≠u j ↔ j= -2) ∧
    watch.fires (run u 27876) ∧ (∀ t<27876, ¬watch.fires (run u t)) ∧
    ¬watch.eventually (clear u) := by
  refine ⟨(switch x y).1,?_,?_,?_⟩
  · obtain ⟨t,le,g⟩ := (dates x y 27876).1.mpr ⟨h,by decide⟩
    have lb := ((dates x y t).1.mp ⟨t,Nat.le_refl _,g⟩).2
    rwa [Nat.le_antisymm le lb] at g
  · intro t lt g
    exact Nat.not_le_of_lt lt ((dates x y t).1.mp ⟨t,Nat.le_refl _,g⟩).2
  rintro ⟨t,g⟩
  exact Nat.not_lt_of_le k ((dates x y t).2.mp ⟨t,Nat.le_refl _,g⟩).1

end Choice

end Rule30.Two.Affine
