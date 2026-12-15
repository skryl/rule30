import Rule30.DoubleTapeRemoteBeat

/-! All five sites are on the period-101 background until the terminal
launch. On a miss they remain on that background forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Two.Feedback.Five
variable {x : Row} {T m t : Nat} {q : Bool} {j : Int}

def column (x : Row) (m : Nat) := shift x (site m+6)
def phaseAt (T m : Nat) := 95+site m+6-origin T

theorem before (h : Terminal x T q) (large : index T≤m)
    (l : t<T+78) (i : Fin 5) :
    run (column x m) t i.val=bit (phaseAt T m+10*t+↑i.val) := by
  let k := (i.val:Int)+(site m+6)
  have w : frame (shift x (origin T)) t (k-t-origin T)=
      frame (stock 0) t (k-t-origin T) := by
    apply light_cone
    intro r lo hi
    rw [shift,h.stocked,Int.add_sub_cancel]
    unfold index at large
    unfold k site at hi
    omega
  rw [move,shift,Int.sub_add_cancel,frame,Int.sub_add_cancel,phase,Nat.zero_add,stock] at w
  rw [column,translated,shift]
  exact w.trans (bit.same (by unfold k phaseAt;omega))

theorem late (x : Row) (T m t : Nat) :
    run (column x m) (T+78+t)=shift (run (Velocity.head (run x T)) t) (offset m) := by
  rw [column,translated,run_add,run_add,Velocity.head]
  have r : frame (run x T) 78=shift (run (run x T) 78) 78 := rfl
  rw [r,translated,translated]
  funext i
  simp only [shift]
  congr 1
  unfold site offset
  omega

theorem aligned (T m t : Nat) :
    bit (phaseAt T m+10*↑(T+78+t:Nat))=bit (95+offset m+10*t) := by
  apply bit.same
  unfold phaseAt site origin offset
  omega

theorem east (h : Lane .right x 0 (-5)) (l : 0<m) (t : Nat) (i : Fin 5) :
    run x t (↑i.val+offset m)=bit (95+offset m+10*t+↑i.val) := by
  have r := (h.right (t/10+1)).2 t (by omega) ((i.val:Int)+offset m-t)
    (by unfold offset;omega)
  rw [frame,Int.sub_add_cancel,stock] at r
  exact r.trans (bit.same (by omega))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
