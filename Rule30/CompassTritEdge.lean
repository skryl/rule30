import Rule30.CompassTritSignal

/-!
The division case needs just two fixed local readings from a command
entry, independent of the rank, the number of trits or any address
lookup. The full carry decision uses the observed address list.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (index)
open Sweep (path target)
open HeadContact (probe)

abbrev Panel := Sweep.Panel

namespace Panel
variable (q : Panel)

def drop (x : Row) := probe x q.source (q.distance 0) && !q.test x 0

theorem fixedSize (n : Nat) : q.distance 0/2<q.sample 0 0 ∧ q.sample 0 0<q.time n := by
  have s := q.early 0
  have a : q.last 0≤q.last (index n) := by
    apply Nat.mul_le_mul_left
    have p := Nat.two_pow_pos (index n)
    unfold Chime.fast
    rw [Nat.pow_zero]
    omega
  have b := q.bound (rfl : index n=_)
  have t := q.window 0
  omega

theorem divides (n : Nat) : q.drop (q.row n)=decide (target n=0) := by
  rw [drop]
  by_cases a : 0=index n
  · rw [(q.stop a).2,(q.decision a).2]
    by_cases h : target n=0
    · simp [h]
    simp [h,show 0<target n by omega]
  have u := q.decreasing (by omega : 0<index n)
  have v := q.geometry 0
  have w := q.geometry (index n)
  have b := Sweep.begins n
  rw [(q.stop (rfl : index n=_)).1 _ v.1 (by omega),decide_eq_false (by omega)]
  rfl

def status (x : Row) (d t : Nat) :=
  (q.trace x t).map (fun js => (q.drop x,empty d js))

theorem observed {n : Nat} (v : valid n) (d t : Nat) :
    q.status (q.row n) d t=
      if t=q.time n then some (decide (target n=0),decide ((registers d n).y=0))
      else none := by
  rw [status,q.exactTrace,q.divides]
  split
  · simp [signal v]
  rfl

end Panel
end Rule30.Rotor.Front.Pair.Compass.Trit
