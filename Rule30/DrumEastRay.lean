import Rule30.DrumEastRelease
import Rule30.RecurrentWrite

/-! A forced route from a differing bit at the right-hand edge of
the backward light cone. Every one-site intervention along this edge
reverses the output. -/
namespace Rule30.DrumEast
open Recurrent (toggle)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ray {x y : Row} {n : Nat} {i : Int}
    (left : ∀ j, i-2*n≤j → j<i → x j=y j)
    (right : run x n (i-n)≠run y n (i-n)) {k : Nat} (within : k≤n) :
    run (toggle (run x k) (i-k)) (n-k) (i-n)=(!run x n (i-n)) := by
  have low (j : Int) (a : i-2*n+k≤j) (b : j<i-k) : run x k j=run y k j :=
    light_cone (fun v lo hi => left v (by omega) (by omega))
  have diff : run x k (i-k)≠run y k (i-k) := by
    intro e
    apply right
    rw [show n=k+(n-k) by omega,run_add,run_add]
    apply light_cone
    intro j lo hi
    by_cases u : j=i-k
    · rw [u,e]
    exact low j (by omega) (by omega)
  have opposite : ∀ v w : Bool,v≠w → w=(!v) := by decide
  rw [← opposite _ _ right]
  conv => rhs; rw [show n=k+(n-k) by omega,run_add]
  rw [show k+(n-k)=n by omega]
  apply light_cone
  intro j lo hi
  rw [toggle]
  split
  · subst j
    exact (opposite _ _ diff).symm
  exact low j (by omega) (by omega)

end Rule30.DrumEast
