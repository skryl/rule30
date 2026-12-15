import Rule30.ForwardLoomSparkMount

/-! The mounted parser preserves each calibrated cell, including
the final cell. Its location is the edge of the retained data. -/
namespace Rule30.ForwardLoom.Spark
open Rotor.Front.Pair.Compass.Queue.Flare.Focus (age aged location)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Lens (stretch factor)
open Ruler (frame)

namespace Mount
variable (q : Mount) (m e : Nat)

def clock := stretch (q.mounted (factor m*e)) m e

theorem wrapper : (q.clock m e).x=q.physical (factor m*e) := rfl
theorem rateAt : (q.clock m e).P=q.ref.P*factor m := rfl
theorem saved (k : Nat) : (q.clock m e).table k (q.clock m e).x=q.ref.table k q.ref.x :=
  (Lens.table (q.mounted _) m e k).trans (q.table _ k)

theorem traced (n : Nat) (i : Int) (l : ray q.t≤i) :
    (q.clock m e).row n i=(stretch q.ref m 0).row (e+n) (i+q.shift) := by
  rw [clock,Lens.row,Lens.row,Nat.mul_add,Clock.add]
  exact q.trace _ _ _ l

theorem notch (k : Nat) (l : k≤rank q.command) :
    (q.clock m e).tap k=q.ref.tap k-q.shift := by
  rw [clock,Lens.tap]
  have d : ray q.t≤q.ref.tap k-q.shift := by
    unfold shift
    rcases Nat.lt_or_eq_of_le l with z|z
    · have := q.ref.decreasing z
      omega
    rw [z];omega
  apply Rightmost.unique ((q.mounted (factor m*e)).change k)
  have a := (age q.ref (factor m*e)).change k
  rw [location] at a
  change Rightmost (frame (q.physical (factor m*e)) (q.ref.P*2^k)) (q.physical (factor m*e)) _
  constructor
  · rw [q.trace _ _ _ d,q.initial _ _ d,Int.sub_add_cancel]
    exact a.1
  intro j h
  rw [q.trace _ _ _ (by omega),q.initial _ _ (by omega)]
  exact a.2 _ (by omega)

theorem point : (q.clock m e).tap (rank q.command)+↑q.t=probe q.t := by
  rw [q.notch _ _ _ (by omega),shift,ray];omega

theorem light {i : Nat} {f : Rule} (l : i≤q.command) (a : Ready f q.ref i) :
    Local f (q.clock m e) i := by
  apply ((a.stretch m 0).localAt e).transport (a:=q.clock m e) rfl
  intro n
  have v : rank i≤rank q.command := by unfold rank;omega
  have g : ray q.t≤q.ref.tap (rank i)-q.shift := by
    unfold shift
    rcases Nat.lt_or_eq_of_le v with z|z
    · have := q.ref.decreasing z;omega
    rw [z];omega
  rw [tap,tap,q.notch _ _ _ v,aged,location,Lens.tap,q.traced _ _ _ _ g,Int.sub_add_cancel]

end Mount
end Rule30.ForwardLoom.Spark
