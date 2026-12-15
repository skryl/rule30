import Rule30.HiddenTileIvyBudTravel

/-! At any completed hold the two physical words differ at
one address only. Replacing that cell in a separate copy
reverses the next packet, leaving all its instructions intact. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Two.Feedback.Five (Held)
open Recurrent (frame)
open Willow (Slot encode)
open Fir (view)

def modify (x : Row) (n u : Nat) :=
  Alder.change x (moment n (u+1)) (position n (u+1)+10)

variable {x y : Row} {r s : Nat → Row} {i a : Slot} {n u : Nat}

theorem Travel.independent (g : Travel r i n y) (h : Travel s a n y) (l : u≤n)
    (j : Int) (e : j<position n (u+1)+12) :
    r (moment n (u+1)) j≠s (moment n (u+1)) j ↔
      j=position n (u+1)+10 ∧ product i≠product a := by
  have z := (g.stored l).unique (h.stored l) (j-position n (u+1)) (by omega)
  rwa [checkpoint,checkpoint,view,view,show position n (u+1)+(j-position n (u+1))=j by omega,
    show j-position n (u+1)=10 ↔ j=position n (u+1)+10 by omega] at z

theorem modified (x : Row) (l : u≤n) :
    frame (Mast.flip (checkpoint (run x) n (u+1)) 10) (3*(n-u+1))=
      modify x n u (length n) := by
  funext k
  rw [checkpoint,Willow.view_flip,frame,Fir.view_run,view,modify,Alder.change,
    if_neg (by unfold length moment stamp;omega),
    show length n-moment n (u+1)=13*(3*(n-u+1)) by unfold length moment stamp;omega,
    show position n (u+1)+(k-6*↑(3*(n-u+1):Nat))=k by unfold position;omega]

theorem Stage.switched (g : Stage x i n y) (l : u≤n) :
    Held (modify x n u (length n)) y (encode (recovered (!product i))) := by
  rw [←modified x l]
  exact (g.travel.stored l).swap.finish

theorem Stage.turn (g : Stage x i n y) :
    Held (run x (length n)) y (encode (next i)) := g.travel.output

end Rule30.HiddenTile.Ivy.Bud
