import Rule30.TrackSpoolSpindlePortalContactWrite

/-!
The tested storage cell is the previous carry write. The input
selector used at the end of the stream does not preconfigure the
answer. Even the bit immediately preceding the output operation is
identical for both choices of selector.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadContact (Clear Reaches probe write)
variable {x y : Row} {i m k : Nat} {a : Bool} {v : List Op} {z j : Int}

theorem reread (h : Restart.Valid v (0,a)) (b : Bool)
    (l : 2^i*(m+1)≤Board.count v a) :
    let x := visit v i a b m
    let y := visit v i a b (m+1)
    Reaches x (-2) (rank i) ∧ Reaches y (-2) (rank i) ∧
    probe x (-2) (rank i)=old m b ∧
    HeadContact.write x (-2) (rank i)=(!old m b) ∧
    probe y (-2) (rank i)=HeadContact.write x (-2) (rank i) ∧
    y (ray i)=HeadContact.write x (-2) (rank i) := by
  obtain ⟨p,c,u,_⟩ := launch h b (by rw [Nat.mul_succ] at l;exact Nat.le_trans (Nat.le_add_right _ _) l : 2^i*m≤Board.count v a)
  obtain ⟨q,d,r,_⟩ := launch h b l
  have w : 0<rank i := by have := (bounds i).1;omega
  have f := c.complement p.1 w
  rw [←(bounds i).2.2,u] at f
  have t : old (m+1) b=(!old m b) := by
    by_cases l : m%2=1
    · simp [old,value,l,show (m+1)%2=0 by omega]
    simp [old,value,l,show (m+1)%2=1 by omega]
  dsimp only
  rw [c.read p.1 w,d.read q.1 w,←(bounds i).2.2,u,f,r,t]
  exact ⟨(HeadContact.reaches_iff p.1).2 c,(HeadContact.reaches_iff q.1).2 d,rfl,rfl,rfl,rfl⟩

theorem Aligned.cone (h : Aligned x y j) (t : Nat)
    (a : j≤z) (l : z+2*↑t<0) : Ruler.frame x t z=Ruler.frame y t z := by
  induction t generalizing z with
  | zero => rw [Ruler.origin,Ruler.origin];exact h _ a (by omega)
  | succ t ih =>
    rw [HeadPilot.tick,HeadPilot.tick,ih a (by omega),ih (z:=z+1) (by omega) (by omega),
      ih (z:=z+2) (by omega) (by omega)]

theorem Aligned.preceding (h : Aligned x y (ray i-1)) :
    before i x=before i y := by
  have g := (bounds i).2.2
  exact h.cone _ (by unfold target Signal.head;omega) (by unfold target Signal.head;omega)

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
