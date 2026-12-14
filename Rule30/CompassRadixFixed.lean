import Rule30.CompassRadixSync
import Rule30.CompassTritFixed

/-!
A literal pair comparison on the fixed empty-header board. All
common reentries use the same relative site and relative tick.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Ruler (frame)
open Trit (plain)

theorem peerTime : plain.sample 0 1=480 := by
  have u (q : Panel) : q.sample 0 1=q.sample 0 0+q.P*2 := by
    simp [Sweep.Panel.sample,Nat.mul_add,Nat.add_assoc]
  rw [u,Trit.sampleDate,show plain.P=32 from rfl]

theorem peerAt (y : Row) (t : Nat) :
    plain.peer (frame y t) 0=Rule30.run y (t+480) ((t:Int)+464) := by
  change frame (frame y t) (plain.sample 0 1) (plain.tap 2)=_
  rw [peerTime,Trit.rays.2.1,←Ruler.add,frame]
  rw [show (-16:Int)+↑(t+480:Nat)=(t:Int)+464 by omega]

theorem fixedBranch {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) (r : Nat) :
    let a := plain.row (fork 0 p x)
    let b := plain.row (fork 1 p x)
    let t := Panel.elapsed plain 2 (0::p) x (2*r)
    Panel.returns plain 2 a (2*r) t ∧ Panel.returns plain 2 b (4*r) t ∧
      Rule30.run a (t+480) ((t:Int)+464)=true ∧
      Rule30.run b (t+480) ((t:Int)+464)=false := by
  obtain ⟨u,v,_,_,g,h⟩ := Panel.repeatBranch plain e r
  rw [←Panel.synchronized plain e r] at v h
  rw [peerAt] at g h
  exact ⟨u,v,g,h⟩

end Rule30.Rotor.Front.Pair.Compass.Radix
