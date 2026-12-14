import Rule30.CompassRadixVisit

/-!
A rightmost difference below all peer readings leaves a command
unchanged. A difference at the terminal peer forces a promotion
and excludes the whole original return interval.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix.Panel
open Gray (index)
open Ruler (frame)
variable (q : Panel)

theorem continueAt {w n j k b : Nat} (h : j=index n) (g : terminal w n k)
    (v : j<k) (p : j<b) {x : Row} (a : Rightmost x (q.row n) (q.tap (b+2))) (t : Nat) :
    q.trace w x t=if 2*q.delay j<t then
      (q.trace w (frame x (q.delay j)) (t-2*q.delay j)).map (j :: ·) else none := by
  have s := q.sameStop h a (q.decreasing (by omega))
  have e : q.go w x j=q.go w (q.row n) j := by
    have f : q.peer x j=q.peer (q.row n) j :=
      Chime.Panel.common a (q.decreasing (by omega : j+2<b+2)) _
    rw [go,go,f]
  rw [q.observed w s,e,q.signal h g,decide_eq_true v,if_pos rfl]

theorem preserved {w n k b : Nat} (g : terminal w n k) (p : k<b)
    {x : Row} (a : Rightmost x (q.row n) (q.tap (b+2))) (t : Nat) :
    q.trace w x t=q.trace w (q.row n) t := by
  revert x t
  refine command (motive:=fun l => ∀ {x}, Rightmost x (q.row l) (q.tap (b+2)) →
    ∀ t, q.trace w x t=q.trace w (q.row l) t) ?_ ?_ n g
  · intro l h u x e t
    have s := q.sameStop h e (q.decreasing (by omega))
    have f : q.peer x k=q.peer (q.row l) k :=
      Chime.Panel.common e (q.decreasing (by omega : k+2<b+2)) _
    have y : q.go w x k=q.go w (q.row l) k := by rw [go,go,f]
    rw [q.observed w s,q.observed w (q.stop h),y,q.signal h u,decide_eq_false (by omega),
      if_neg (by decide),if_neg (by decide : ¬false=true)]
  intro l j h v u ih x e t
  rw [q.continueAt h u v (by omega) e,q.observed w (q.stop h),q.signal h u,
    decide_eq_true v,if_pos rfl,q.enter h,ih (q.pass h e)]

theorem forced {w n k : Nat} (g : terminal w n k)
    {x : Row} (a : Rightmost x (q.row n) (q.tap (k+2)))
    {t : Nat} (f : t≤q.span n (write n k)+q.last k) : q.trace w x t=none := by
  revert x t
  refine command (motive:=fun l => ∀ {x}, Rightmost x (q.row l) (q.tap (k+2)) →
    ∀ {t}, t≤q.span l (write l k)+q.last k → q.trace w x t=none) ?_ ?_ n g
  · intro l h u x e t v
    have s := q.sameStop h e (q.decreasing (by omega))
    have z : q.peer x k=(!q.peer (q.row l) k) :=
      Bool.eq_not_of_ne (Ruler.front e (q.sample k 1)).1
    have p := (q.fastBound k).2
    rw [q.outside h] at v
    rw [q.observed w s,go,u.1.2.1,z,q.operand h,Gray.state,Gray.separated,u.1.2.2,
      if_pos (by decide),if_neg (by omega)]
  intro l j h v u ih x e t r
  rw [q.continueAt h u v v e]
  split
  · rw [q.inside h u v] at r
    rw [ih (q.pass h e) (by omega)]
    rfl
  rfl

end Rule30.Rotor.Front.Pair.Compass.Radix.Panel
