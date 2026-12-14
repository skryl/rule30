import Rule30.CompassChimeLatch

/-!
An exact return event. At local time t look at the scan through t.
If it has stopped, use its physical distance to get the two dates.
Only after the first candidate is due does the event inspect the
latch and gate. No part of this predicate reads the rank.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime.Panel
open Gray (index)
open HeadContact (probe Stops)
open Ruler (frame)

variable (q : Panel)

def deadline (x : Row) (j : Nat) := q.P*span j (q.long x j)
def event (x : Row) (t : Nat) : Bool :=
  if q.seen x t then
    let j := q.lookup (q.scan x t)
    if q.P*fast j≤t then decide (t=q.deadline x j) else false
  else false

def ticks (n : Nat) := q.P*duration n

theorem limits (x : Row) (j : Nat) :
    q.P*fast j≤q.deadline x j ∧ q.deadline x j≤q.P*slow j := by
  have h := order j
  have u := Nat.mul_le_mul_left q.P (show fast j≤slow j by omega)
  rw [deadline,span]
  split <;> omega

theorem ready (j : Nat) : q.distance j/2<q.P*fast j := by
  have p := q.promptly j
  exact Nat.lt_of_lt_of_le p (Nat.mul_le_mul_left _ (by unfold fast;omega))

theorem afterStop {x : Row} {j : Nat} (s : Stops x q.source (q.distance j))
    {t : Nat} (p : q.distance j/2≤t) :
    q.scan x t=q.distance j ∧ q.seen x t=true ∧ q.lookup (q.scan x t)=j := by
  have u := (q.geometry j).1
  have r : q.scan x t=q.distance j := by
    have a : q.distance j-1+1=q.distance j := by omega
    rw [scan,Tally.found (show q.distance j-1≤2*t by omega) (by rw [a];exact s.2)
      (fun i hi => s.1 (i+1) (by omega) (by omega)),a]
  rw [seen,r,q.read]
  exact ⟨rfl,s.2,rfl⟩

theorem exactEvent {x : Row} {j : Nat} (s : Stops x q.source (q.distance j))
    (t : Nat) : q.event x t=decide (t=q.deadline x j) := by
  have z := (q.limits x j).1
  have r := q.ready j
  rw [event]
  by_cases a : q.distance j/2≤t
  · obtain ⟨_,h,g⟩ := q.afterStop s a
    rw [h,if_pos rfl]
    dsimp only
    rw [g]
    split
    · rfl
    rw [decide_eq_false (by omega)]
  have f : q.seen x t=false :=
    s.1 _ (Nat.succ_pos _) (by have := q.bounded x t;omega)
  rw [f,if_neg (by decide),decide_eq_false (by omega)]

theorem normal {n j : Nat} (h : j=index n) :
    q.deadline (q.row n) j=q.ticks n := by rw [deadline,q.enabled h,h];rfl

theorem alarm (n t : Nat) :
    q.event (q.row n) t=decide (t=q.ticks n) := by
  rw [q.exactEvent (q.stop rfl),q.normal rfl]

theorem positive (n : Nat) : 0<q.ticks n := by
  have h := q.ready (index n)
  have u := (q.limits (q.row n) (index n)).1
  rw [q.normal rfl] at u
  omega

theorem transition (n : Nat) :
    frame (q.row n) (q.ticks n)=q.row (Turn.step n) := by
  rw [row,ticks,q.offset,row,advance]

end Rule30.Rotor.Front.Pair.Compass.Chime.Panel
