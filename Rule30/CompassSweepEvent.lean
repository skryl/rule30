import Rule30.CompassSweepPath

/-!
A finite observer at trial time t. A promotion gives the child
the available time minus the round trip. The same moving scan and
the same one-cell test are restarted. No list of addresses, number
of stages, or rank is supplied.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (index)
open HeadContact (Stops)
open Ruler (frame)
variable (q : Panel)

def trace (x : Row) (t : Nat) : Option (List Nat) :=
  if q.seen x t then
    let j := q.lookup (q.scan x t)
    if q.last j≤t then
      if q.test x j then
        if 2*q.delay j<t then
          (trace (frame x (q.delay j)) (t-2*q.delay j)).map (j :: ·)
        else none
      else if t=q.last j then some [j] else none
    else none
  else none
termination_by t
decreasing_by
  have p := q.fastBound j
  exact Nat.sub_lt (by omega) (Nat.mul_pos (by decide) (show 0<q.delay j by omega))

def event (x : Row) (t : Nat) := (q.trace x t).isSome

theorem observed {x : Row} {j : Nat} (s : Stops x q.source (q.distance j)) (t : Nat) :
    q.trace x t=
      if q.test x j then
        if 2*q.delay j<t then
          (q.trace (frame x (q.delay j)) (t-2*q.delay j)).map (j :: ·)
        else none
      else if t=q.last j then some [j] else none := by
  have u : q.distance j/2<q.last j := q.ready j
  have k := q.fastBound j
  rw [trace]
  by_cases p : q.distance j/2≤t
  · obtain ⟨_,a,b⟩ := q.afterStop s p
    rw [a,if_pos rfl]
    dsimp only
    rw [b]
    by_cases v : q.last j≤t
    · rw [if_pos v]
    rw [if_neg v,if_neg (by omega : ¬2*q.delay j<t),if_neg (by omega : t≠q.last j)]
    simp
  have f : q.seen x t=false :=
    s.1 _ (Nat.succ_pos _) (by have := q.bounded x t;omega)
  rw [f,if_neg (by decide),if_neg (by omega : ¬2*q.delay j<t),if_neg (by omega : t≠q.last j)]
  simp

theorem exactTrace (n t : Nat) :
    q.trace (q.row n) t=if t=q.time n then some (path n) else none := by
  induction n using command generalizing t with
  | finish n j h p =>
    rw [q.observed (q.stop h),(q.decision h).2,decide_eq_false (by omega),if_neg (by decide),
      q.outside h p,singleton h p]
  | again n j h p ih =>
    have a := (q.fastBound (index (n+2^j))).1
    have b := q.bound (rfl : index (n+2^j)=_)
    rw [q.observed (q.stop h),(q.decision h).2,decide_eq_true p,if_pos rfl,
      q.enter h,q.inside h p,(descend h p).1]
    split
    · rw [ih]
      split
      · rw [if_pos (by omega)];rfl
      rw [if_neg (by omega)];rfl
    rw [if_neg (by omega)]

theorem alarm (n t : Nat) : q.event (q.row n) t=decide (t=q.time n) := by
  rw [event,q.exactTrace]
  split <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
