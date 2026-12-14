import Rule30.CompassSweepReturn

/-!
A changed ray beyond all the tests leaves the entire trace intact.
Changing the ray used by the final one-cell test leaves the earlier
stages intact but forces a promotion at that test. The original
return and a further full stage of trial dates are then impossible.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (index)
open Ruler (frame)
variable (q : Panel)

theorem go {n j k : Nat} (h : j=index n) (v : j<target n) (p : j<k) {x : Row}
    (a : Rightmost x (q.row n) (q.tap (k+2))) (t : Nat) :
    q.trace x t=if 2*q.delay j<t then
      (q.trace (frame x (q.delay j)) (t-2*q.delay j)).map (j :: ·) else none := by
  have s := q.sameStop h a (q.decreasing (by omega))
  have e : q.test x j=q.test (q.row n) j :=
    Chime.Panel.common a (q.decreasing (by omega : j+2<k+2)) _
  rw [q.observed s,e,(q.decision h).2,decide_eq_true v,if_pos rfl]

theorem pass {n j k : Nat} (h : j=index n) {x : Row}
    (a : Rightmost x (q.row n) (q.tap (k+2))) :
    Rightmost (frame x (q.delay j)) (q.row (n+2^j)) (q.tap (k+2)) := by
  rw [←q.enter h]
  exact Ruler.front a _

theorem intact {n k : Nat} (p : target n<k) {x : Row}
    (a : Rightmost x (q.row n) (q.tap (k+2))) (t : Nat) :
    q.trace x t=q.trace (q.row n) t := by
  induction n using command generalizing x t with
  | finish n j h v =>
    have s := q.sameStop h a (q.decreasing (by omega))
    have e : q.test x j=q.test (q.row n) j :=
      Chime.Panel.common a (q.decreasing (by omega : j+2<k+2)) _
    rw [q.observed s,q.observed (q.stop h),e,(q.decision h).2,decide_eq_false (by omega),
      if_neg (by decide),if_neg (by decide : ¬false=true)]
  | again n j h v ih =>
    have b : target (n+2^j)<k := by rw [promote h v];exact p
    rw [q.go h v (by omega) a,q.observed (q.stop h),(q.decision h).2,decide_eq_true v,
      if_pos rfl,q.enter h,ih b (q.pass h a)]

theorem forced {n : Nat} {x : Row} (a : Rightmost x (q.row n) (q.tap (target n+2)))
    {t : Nat} (f : t≤q.time n+q.last (target n)) : q.trace x t=none := by
  induction n using command generalizing x t with
  | finish n j h v =>
    have s := q.sameStop h a (q.decreasing (by omega))
    rw [←v] at a f
    have e : q.test x j=(!q.test (q.row n) j) :=
      Bool.eq_not_of_ne (Ruler.front a (q.sample j 0)).1
    have p := (q.fastBound j).2
    rw [q.outside h v] at f
    rw [q.observed s,e,(q.decision h).2,decide_eq_false (by omega),if_pos (by decide),
      if_neg (by omega)]
  | again n j h v ih =>
    rw [q.go h v v a]
    split
    · have u := q.pass h a
      rw [←promote h v] at u
      rw [q.inside h v,←promote h v] at f
      rw [ih u (by omega)]
      rfl
    rfl

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
