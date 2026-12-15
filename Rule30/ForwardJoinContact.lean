import Rule30.ForwardJoinWrite

/-!
The local state immediately to the right of the arriving pair
is always one. Hence on the first right step from contact the
common right bit flips, however the unseen cells are filled.
-/
namespace Rule30.ForwardJoin
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel)
open CTS (Program)
open ForwardEdge (Port At film index)
open ForwardDuet (distance)
open ForwardLocal (lag)
open ForwardPulse (rail)
open ForwardDelay (view)

variable {p : Program} {O j T : Nat} {z : Port}

theorem room (f : At p O z j T) : 0<z.pose.lag := by
  have c := f.aligned.high
  have l := c.1
  have k := c.2.1
  simp only [index,film,f.date] at l k
  have v : (panel p).tap j≠ -3 := by
    intro e
    rw [e,ForwardLocal.third] at k
    contradiction
  rw [f.delay,lag,distance,index]
  dsimp only
  omega

theorem neighbour (f : At p O z j T) : z.pose.scene 1=true := by
  have u := room f
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt u)
  have k := f.delay
  rw [h] at k
  have c := ((ForwardDuet.gap f.aligned).contact (ForwardDuet.live f.aligned)).1 n
    (show n<lag (index p z j) by omega)
  simp only [index,film,f.date] at c
  rw [f.scene,h,view,frame,show rail (-2) (n+1)+1+↑(n+1)= -2-↑n by unfold rail;omega,
    run,step,localRule,c.1,c.2]
  rfl

theorem flip (f : At p O z j T) :
    frame z.pose.scene 1 0= !z.pose.scene 0 := by
  change localRule (z.pose.scene 0) (z.pose.scene 1) (z.pose.scene 2)=_
  rw [localRule,neighbour f]
  simp

end Rule30.ForwardJoin
