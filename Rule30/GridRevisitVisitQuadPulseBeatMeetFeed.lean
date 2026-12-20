import Rule30.GridRevisitVisitQuadPulseBeatMeetRelay

/-!
Program only a finite interval to the west of the incoming pulse train. It may be prepared for any fixed turn while leaving the rising train and every future increment intact.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (East western)
open Arithmetic (Agree)

def fill (x : Row) (w l : Nat) (s : Tape) :=
  withBits x (Rec.concat (western x) w s) (w+l)

def delay (k : Nat) (s : Tape) := Repeat.unscan (stack (8*k)) s
def place (h j k l : Nat) (s : Tape) := fill (Meet.load h j) (width h) l (delay k s)

variable {x y : Row} {w h j k l : Nat} {s : Tape}

theorem fill_ok (q : East x 4) (w l : Nat) (s : Tape) :
    Patch x (fill x w l s) (w+l) ∧
    (∀p : Int, -↑w<p → fill x w l s p=x p) ∧
    Agree l (drop (western (fill x w l s)) w) s := by
  obtain ⟨a,b⟩ := withBits_ok q (Rec.concat (western x) w s) (w+l)
  refine ⟨a,?_,?_⟩
  · intro p z
    by_cases t : 0<p
    · exact a p (.inl t)
    let r := (-p).toNat
    rw [show p= -↑r by unfold r;omega]
    exact (b r (by unfold r;omega)).trans (if_pos (by unfold r;omega))
  intro r m
  exact (b (w+r) (by omega)).trans (congrFun (Rec.tail _ _ _) r)

theorem preserve (q : Active x (w+port j) j false) (a : Patch x y (w+l)) (d : l≤room j) :
    Active y (w+port j) j false := by
  refine ⟨a.wind q.1,?_,?_⟩
  · intro t e
    have f : t<12*j+11 := by
      rw [List.length_append,List.length_reverse,stack,Field.train_size,
        show (Field.register false).length=11 by rfl] at e
      exact e
    rw [←q.2.1 t e,trit,trit,a.cone (by unfold port;unfold room at d;omega),
      a.cone (by unfold port;unfold room at d;omega)]
  rw [←q.2.2]
  funext r
  exact a _ (.inr (by unfold port;unfold room at d;omega))

theorem outer (h j k l : Nat) (s : Tape) (d : l≤room j) (u : Nat) :
    Active (frame (place h j k l s) (96*u)) (width h+port (j+u)) (j+u) false := by
  induction u with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Ruler.origin]
    exact preserve (Nest.Splice.loaded _ _ _) (fill_ok (exterior h j).1 _ _ _).1 d
  | succ u ih =>
    rw [Nat.mul_succ,Ruler.add,←Nat.add_assoc,
      show width h+port (j+u+1)=width h+port (j+u)+152 by unfold port;omega]
    exact ih.advance (by unfold port;omega)

theorem present (e : k≤h) (j l : Nat) (s : Tape) :
    let y := frame (place h j k l s) (96*k)
    East y 4 ∧ Remain y (width h) (h-k) ∧ Agree l (drop (western y) (width h)) s := by
  obtain ⟨a,f,d⟩ := fill_ok (exterior h j).1 (width h) l (delay k s)
  have q := a.wind (exterior h j).1
  have u : Remain (place h j k l s) (width h) (k+(h-k)) := by
    rw [Nat.add_sub_of_le e]
    intro t v
    have eq := Ruler.same (a:=1-↑(width h)) (fun p m => f p (by omega)) t
    rw [←front h j t v,trit,trit,place,eq _ (by omega),eq _ (by omega)]
  refine ⟨?_,u.advance,?_⟩
  · rw [show 96*k=12*(8*k) by omega];exact periodic q _
  rw [u.supply q (space h)]
  intro i z
  exact (fillLocalMany d (stack (8*k)) i z).trans (congrFun (Repeat.packed _ _) i)

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
