import Rule30.CompassRadixFeedback

/-!
The two choices recur at common elapsed times. At those dates the
moving rows have a fixed offset on the same underlying orbit.
Disjointness of return rows thus gives no disjointness assertion
for a detector applied every tick.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Ruler (frame)

theorem offset {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) :
    Chime.phase (fork 1 p x)=Chime.phase (fork 0 p x)+98 := by
  obtain ⟨a,b⟩ := select e
  have u := (literal e).1
  have g : 1=Gray.index (fork 0 p x+1) := by
    rw [a,show 8*rank 3 p x+4+1=2*(2*(2*rank 3 p x+1))+1 by omega,
      Chime.high,Chime.low]
  rw [show fork 1 p x=fork 0 p x+1+1 by omega,Chime.simple g,Chime.simple u]
  rfl

namespace Panel
variable (q : Panel)

theorem synchronized {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) (r : Nat) :
    q.elapsed 2 (0::p) x (2*r)=q.elapsed 2 (1::p) (2*x) (4*r) := by
  have u := offset e
  have v := offset (recurring e r)
  simp only [fork,Nat.zero_add,Nat.one_mul,show 1+1=2 by decide] at u v
  rw [show 2*(x+2*r)=2*x+4*r by omega] at v
  rw [elapsed,elapsed,span,span,u,v,Nat.add_sub_add_right]

theorem shifted {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) (t : Nat) :
    frame (q.row (fork 0 p x)) (q.P*98+t)=frame (q.row (fork 1 p x)) t := by
  rw [Ruler.add,Chime.Panel.row,Chime.Panel.row,Chime.Panel.offset,offset e]

end Panel
end Rule30.Rotor.Front.Pair.Compass.Radix
