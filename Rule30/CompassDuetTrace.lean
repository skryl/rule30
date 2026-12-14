import Rule30.CompassDuetGate

/-!
Use one literal raw reading at address zero. The higher stages
use the existing Radix observer. No program bit is passed to the
detector as an argument.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet.Panel
open Gray (index)
open HeadContact (Stops)
open Ruler (frame)
variable (q : Panel)

def probe (x : Row) (j : Nat) := if j=0 then q.raw x else q.go 2 x j

def trace (x : Row) (t : Nat) : Option (List Nat) :=
  if q.seen x t then
    let j := q.lookup (q.scan x t)
    if q.last j≤t then
      if q.probe x j then
        if 2*q.delay j<t then
          (Radix.Panel.trace q 2 (frame x (q.delay j)) (t-2*q.delay j)).map (j :: ·)
        else none
      else if t=q.last j then some [j] else none
    else none
  else none

def event (x : Row) (t : Nat) := (q.trace x t).isSome

theorem within : q.P*7<q.last 0 := by
  rw [Sweep.Panel.last]
  exact Nat.mul_lt_mul_of_pos_left (by decide) (q.e.positive _)

theorem observed {x : Row} {j : Nat} (s : Stops x q.source (q.distance j)) (t : Nat) :
    q.trace x t=
      if q.probe x j then
        if 2*q.delay j<t then
          (Radix.Panel.trace q 2 (frame x (q.delay j)) (t-2*q.delay j)).map (j :: ·)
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

theorem same {n : Nat} (h : 0≠index n ∨ q.mode=true) (t : Nat) :
    q.trace (q.row n) t=Radix.Panel.trace q 2 (q.row n) t := by
  have s := q.stop (show index n=index n from rfl)
  rw [q.observed s,Radix.Panel.observed q 2 s]
  have v : q.probe (q.row n) (index n)=q.go 2 (q.row n) (index n) := by
    rw [probe]
    split
    · rename_i u
      rw [u,q.slow (h.resolve_left (fun g => g u.symm)),Radix.Panel.go,
        Radix.withinBlock (by decide),decide_eq_true (by decide)]
      rfl
    rfl
  rw [v]

theorem triple {n : Nat} (h : 0=index n) (b : q.raw (q.row n)=true) (t : Nat) :
    q.trace (q.row n) t=
      if 2*q.last 0<t then
        (Radix.Panel.trace q 2 (q.row (n+1)) (t-2*q.last 0)).map (0 :: ·)
      else none := by
  rw [q.observed (q.stop h),probe,if_pos rfl,b,if_pos rfl,q.enter h,
    show q.delay 0=q.last 0 from rfl]

end Rule30.Rotor.Front.Pair.Compass.Duet.Panel
