import Rule30.CompassTritSelector

/-!
Passing tap k forbids every successful trace through the time of a
final stage at k. This applies to an arbitrary row, including a row
obtained from a one-cell intervention.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit.Panel
open Gray (index)
open Sweep (target)
open HeadContact (Reaches probe)
open Ruler (frame)
variable (q : Panel)

theorem farther {d k : Nat} (p : q.distance k<d) : k<q.lookup d := by
  have f := (Odometer.first_spec (fun j => decide (q.distance j=d)) (d+2)).2.2
  change decide (q.distance (q.lookup d)=d)=false → q.lookup d=d+2 at f
  by_cases a : q.distance (q.lookup d)=d
  · by_cases t : q.lookup d<k
    · have b := q.decreasing t
      have c := (q.geometry k).2.1
      have e := (q.geometry (q.lookup d)).2.1
      omega
    by_cases t : q.lookup d=k
    · rw [t] at a;omega
    omega
  have v := (q.e.bounds (q.i+k)).1
  rw [f (decide_eq_false a)]
  unfold Tally.Board.distance at p
  omega

theorem costlier {k j : Nat} (p : k<j) : q.last k<q.last j := by
  apply Nat.mul_lt_mul_of_pos_left _ (q.e.positive q.i)
  have a := Nat.pow_le_pow_right (by decide : 0<2) p
  have b := Nat.two_pow_pos k
  rw [Nat.pow_succ] at a
  unfold Chime.fast;omega

theorem slow {x : Row} {k t : Nat} (u : Reaches x q.source (q.distance k+1))
    (p : t≤q.last k) : q.trace x t=none := by
  rw [Sweep.Panel.trace]
  split
  · rename_i a
    have e : q.distance k<q.scan x t := by
      by_cases v : q.scan x t<q.distance k+1
      · have b : q.seen x t=false := u _ (Nat.succ_pos _) v
        rw [b] at a;contradiction
      omega
    have r := q.costlier (q.farther e)
    dsimp only
    rw [if_neg (by omega)]
  rfl

theorem passing {n j : Nat} {x : Row} (h : j=index n)
    (a : Rightmost x (q.row n) (q.tap j)) : Reaches x q.source (q.distance j+1) := by
  have v := q.decreasing (show j<j+1 by omega)
  have f := q.contact (Nat.le_of_eq h) x (fun i p =>
    (a.2 _ p).trans (Chime.Panel.early q h _ (by omega)))
  have b := a.1
  rw [(q.launch h).1] at b
  exact f.2.2.2.1.mpr (Bool.eq_false_iff.mpr b)

end Rule30.Rotor.Front.Pair.Compass.Trit.Panel
