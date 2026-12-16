import Rule30.DoubleRelayBobbinTrackHeddleUniqueSite
import Rule30.Ruler

/-! The Heddle west and any positive right-moving time translate
already differ within eight sites of the arm. This bounds every
rightmost moving discrepancy without using a tap search. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open HiddenTile.Fir (view view_run)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

def edge (d : Nat) (j : Int) :=
  if j< -3 then bit (99+j+39*↑d) else (pad (d%11)).testBit (j+3).toNat

private def near (r : Nat) : Int :=
  -8+↑(((0x1e7deef36bbedbfbdcdbddfdefdffcdbcd76fc7fffdbedffbb5df6de6ff75eefeefd7deefffdfff3fffedbddffbaefe79bcd769ef5cd:Nat) >>> (3*r))%8)

private theorem allPhases : ∀r : Fin 143,
    let d := r.val+1
    let j := near r.val
    (-8:Int)≤j ∧ j<0 ∧ j-↑d< -3 ∧ edge d j≠bit (99+j-↑d) := by decide +kernel

variable {x : Row} {t d : Nat} {i y : Int}

theorem exposed (l : 0<d) :
    ∃j : Int, -8≤j ∧ j<0 ∧ j-↑d< -3 ∧ edge d j≠bit (99+j-↑d) := by
  let r : Fin 143 := ⟨(d-1)%143,by omega⟩
  let j := near r.val
  have s : -8≤j ∧ j<0 ∧ j-↑((d-1)%143+1:Nat)< -3 ∧
      edge ((d-1)%143+1) j≠bit (99+j-↑((d-1)%143+1:Nat)) := allPhases r
  obtain ⟨u,v,f,g⟩ := s
  refine ⟨j,u,v,by omega,?_⟩
  rw [same (i:=99+j-↑d) (j:=99+j-↑((d-1)%143+1:Nat)) (by omega)]
  unfold edge at g ⊢
  by_cases b : j< -3
  · rw [if_pos b] at g ⊢
    rw [same (i:=99+j+39*↑d)
      (j:=99+j+39*↑((d-1)%143+1:Nat)) (by omega)]
    exact g
  rw [if_neg b] at g ⊢
  rw [show d%11=((d-1)%143+1)%11 by omega]
  exact g

theorem visible (h : At x t i) (d : Nat) (j : Int) (l : -8≤j) (u : j<0) :
    run x (t+d) (i+j)=edge d j := by
  have f := remains h d
  rw [edge]
  split
  next v =>
    have a := f.base j v
    rw [view] at a
    rw [a]
    exact same (by omega)
  next v =>
    have a := Center.word_bit (view (run x (t+d)) i) (-3) (show (j+3).toNat<3 by omega)
    rw [f.fixed,show (-3:Int)+↑(j+3).toNat=j by omega,view] at a
    exact a.symm

theorem difference (h : At x t i) (l : 0<d) :
    ∃j : Int, -8≤j ∧ j<0 ∧ run x (t+d) (i+j)≠run x t (i+j-↑d) := by
  obtain ⟨j,u,v,w,r⟩ := exposed l
  have m := h.1 _ w
  rw [view,show i+(j-↑d)=i+j-↑d by omega,show 96+(j-↑d- -3)=99+j-↑d by omega] at m
  exact ⟨j,u,v,by rw [visible h _ _ u v,m];exact r⟩

theorem wave (h : At x t i) (l : 0<d) (e : Rightmost (Ruler.frame x d) x y) :
    i-↑t-↑d-8≤y := by
  obtain ⟨j,u,v,w⟩ := difference h l
  apply Int.le_of_not_gt
  intro z
  have m := (Ruler.front e t).2 (i+j-↑d-↑t) (by omega)
  rw [←Ruler.add,Ruler.frame,Ruler.frame,Nat.add_comm d t,
    show i+j-↑d-↑t+↑(t+d:Nat)=i+j by omega,Int.sub_add_cancel] at m
  exact w m

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
