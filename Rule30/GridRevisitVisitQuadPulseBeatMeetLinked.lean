import Rule30.GridRevisitVisitQuadPulseBeatMeetBoard

/-!
A one-cell change at any positive outer count rewrites every later toggle up to contact. Both pulse counts keep their original values. The outer train stays valid at every subsequent turn, even after contact.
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

namespace Quad.Pulse.Beat.Toggle.Meet
open Three (East western)
open Ruler (frame)

structure Linked (x : Row) (w h j : Nat) (b : Bool) : Prop where
  room : 2≤w
  left : Remain x w h
  data : Holds (western x) w b
  right : Active x (w+port j) j false

variable {x : Row} {w h j k : Nat} {b : Bool}

theorem linked (l : k≤h) (j : Nat) :
    Linked (reading h j k) (width h) (h-k) (j+k) (alt false (j+k)) :=
  ⟨space _,(countdown l j).1,live l j,outer _ _ _⟩

theorem Linked.contact (a : Linked x w h j b) :
    Contact (frame x 39) w (decide (0<h)) b :=
  sense a.right.1 a.room a.left.input a.data

theorem Linked.gate (a : Linked x w h j b) :
    western (frame x 40) (w+30)=(decide (0<h) && b) := by
  rw [show 40=39+1 by rfl,Ruler.add]
  exact a.contact.output

theorem Linked.forever (a : Linked x w h j b) (k : Nat) :
    Active (frame x (96*k)) (w+port (j+k)) (j+k) false := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero,Ruler.origin];exact a.right
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,←Nat.add_assoc,show w+port (j+k+1)=w+port (j+k)+152 by
      unfold port;omega]
    exact ih.advance (by unfold port;omega)

theorem Linked.after (a : Linked x w h j b) (l : k≤h) :
    Linked (frame x (96*k)) w (h-k) (j+k) (alt b k) := by
  have u : Remain x w (k+(h-k)) := by rw [Nat.add_sub_of_le l];exact a.left
  let y := board (drop (western x) w)
  have c : Core y b := by
    refine ⟨(installed _).1,?_⟩
    rw [show western y=_ from (installed _).2]
    intro d p
    rw [Nat.zero_add];exact a.data _ p
  have f := u.drive a.right.1 a.room c.1 (installed _).2.symm
  refine ⟨a.room,u.advance,?_,a.forever k⟩
  intro d p
  exact (congrFun f d).trans (by simpa only [Nat.zero_add] using (c.visit k).2 d p)

theorem Linked.set (a : Linked x w h j b) (p : 0<j) (z : Bool) :
    Linked (force x (w+29) z) w h j z := by
  have q : Patch x (force x (w+29) z) (w+30) :=
    fun _ l => if_neg (by omega)
  have e : ∀i : Int,i≥ -↑w → force x (w+29) z i=x i :=
    fun _ l => if_neg (by omega)
  refine ⟨a.room,?_,?_,q.wind a.right.1,?_,?_⟩
  · intro t l
    rw [←a.left t l,trit,trit,Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  · have d : ∀b z : Bool, ∀r : Fin 36,
        (if r.val=29 then z else (word b).testBit r.val)=(word z).testBit r.val := by
      decide +kernel
    intro r l
    have f := a.data r l
    unfold western at f
    simp only [western,force,show ((-↑(w+r:Nat):Int)= -↑(w+29:Nat))=(r=29) by apply propext;omega,f]
    exact d b z ⟨r,l⟩
  · intro t l
    have g : t<12*j+11 := by
      rw [List.length_append,List.length_reverse,stack,Field.train_size,
        show (Field.register false).length=11 by rfl] at l
      exact l
    rw [←a.right.2.1 t l,trit,trit,q.cone (by unfold port;omega),q.cone (by unfold port;omega)]
  rw [←a.right.2.2]
  funext r
  exact q _ (.inr (by unfold port;omega))

theorem intervention (l : k≤h) (j : Nat) (p : 0<j+k) (z : Bool) :
    let x := force (reading h j k) (width h+29) z
    (∀d,Active (frame x (96*d)) (width h+port (j+k+d)) (j+k+d) false) ∧
    ∀d,k+d≤h →
      western (frame x (96*d+40)) (width h+30)=(decide (k+d<h) && alt z d) := by
  have u := (linked l j).set p z
  refine ⟨u.forever,?_⟩
  intro d t
  rw [Ruler.add,show decide (k+d<h)=decide (0<h-k-d) by simp;omega]
  exact (u.after (k:=d) (by omega)).gate

end Quad.Pulse.Beat.Toggle.Meet

end Rule30.Grid.Revisit.Visit
