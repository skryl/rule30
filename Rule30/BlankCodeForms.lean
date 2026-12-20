import Rule30.BlankCodeExtend

/-!
Here is the second family from the thirteen-site test.
Write (101110)^n followed by 11000001110011001.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace PairWord

def second (n : Nat) (i : Int) :=
  decide (0≤i ∧
    ((i<6*↑n ∧ i%6≠1 ∧ i%6≠5) ∨ i=6*↑n ∨ i=6*↑n+1 ∨
      (6*↑n+7≤i ∧ i≤6*↑n+9) ∨ i=6*↑n+12 ∨ i=6*↑n+13 ∨ i=6*↑n+16))

theorem secondSpan (n : Nat) : Whole (second n) 0 (6*↑n+16) :=
  ⟨⟨decide_eq_true (by omega),fun _ _ => decide_eq_false (by omega)⟩,
    decide_eq_true (by omega),fun _ _ => decide_eq_false (by omega)⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem firstBase (r : Int) : run (Equality.seed 8) 7 (-7+r)=pattern 2939 28 r := by
  apply start (Equality.edges _) (by omega) (by omega) (by omega)
  decide +kernel

theorem secondBase (r : Int) : run (second 3) 7 (-7+r)=pattern 7291 36 r := by
  apply start (secondSpan _) (by omega) (by omega) (by omega)
  decide +kernel

theorem secondStep (r : Int) : run (second 4) 7 (-7+r)=pattern 7291 42 r := by
  apply start (secondSpan _) (by omega) (by omega) (by omega)
  decide +kernel

theorem firstSeven (k : 8≤n) (r : Int) :
    run (Equality.seed n) 7 (-7+r)=pattern 2939 (3*↑n+4) r := by
  induction k generalizing r with
  | refl => exact firstBase r
  | @step n l ih =>
    have range : 8≤n := l
    rw [show (3:Int)*↑(n+1:Nat)+4=3*↑n+4+3 by omega]
    refine extend ih (by omega) (by omega) ?_ ?_ r
    · intro j v
      unfold Equality.seed
      exact decide_eq_decide.mpr (by omega)
    intro j v
    unfold Equality.seed
    exact decide_eq_decide.mpr (by omega)

theorem secondSeven (k : 3≤n) (r : Int) :
    run (second n) 7 (-7+r)=pattern 7291 (6*↑n+18) r := by
  by_cases a : n=3
  · subst n;exact secondBase r
  have h : 4≤n := by omega
  clear k a
  induction h generalizing r with
  | refl => exact secondStep r
  | @step n l ih =>
    have range : 4≤n := l
    rw [show (6:Int)*↑(n+1:Nat)+18=6*↑n+18+6 by omega]
    refine extend ih (by omega) (by omega) ?_ ?_ r
    · intro j v
      unfold second
      exact decide_eq_decide.mpr (by omega)
    intro j v
    unfold second
    exact decide_eq_decide.mpr (by omega)

end PairWord

end Rule30.BlankCode
