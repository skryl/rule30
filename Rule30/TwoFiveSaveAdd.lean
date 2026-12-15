import Rule30.TwoFiveSavePair

/-!
A full adder retaining both of its outputs on separate packet
rails. Replacing the sum bit either way preserves the true carry.
The packet is ready for subsequent two-bit register operations.
-/
namespace Rule30.Two.Feedback.Five.Save.Full
open Recurrent
open Add (Column)
set_option Elab.async false

def route := Device.keys [0,7,1]
def device (u : Column) := u.head.seq ((gate true u.y).seq route)
def pair (u : Column) (b : Bool) : Bits := ⟨u.total b,u.carry b⟩
def sum (x : Row) (e : Bool) := !(adjust (run x 93) (-41) e (-41))
def after (x : Row) (e : Bool) := settle (adjust (run x 93) (-41) e) (-41)
def second (x : Row) := !(run x 91 (-43))

theorem cost (u : Column) : (device u).cost=17 := rfl

theorem wire (u : Column) (b e : Bool) :
    answer true (u.middle b) u.y=u.total b ∧
    route.action (out true (u.middle b) u.y e)=(Bits.mk (u.total b ^^ e) (u.carry b)).code := by
  rcases u with ⟨a,d⟩
  decide +revert +kernel

theorem action (u : Column) (b : Bool) :
    (device u).action (Add.Write.label b)=(pair u b).code := by
  have a := (wire u b false).2
  rw [Bool.xor_false] at a
  exact a

variable {x y : Row} {u : Column} {b : Bool}

abbrev Active (u : Column) (x y : Row) (b : Bool) :=
  (device u).Live x y (Add.Write.label b)

theorem entered (h : Active u x y b) :
    Live (frame x 5) (Control.Dense.load route.tape y) true (u.middle b) u.y :=
  (Device.Live.split (Device.Live.split (d:=u.head) (e:=(gate true u.y).seq route) h).2).1

theorem writes (h : Active u x y b) (e : Bool) :
    Add.left x=u.x ∧ Add.pivot x=(u.x ^^ b) ∧ second x=u.y ∧ sum x e=(u.total b ^^ e) := by
  obtain ⟨a,f⟩ := Column.pivot_read (u:=u)
    (Device.Live.split (d:=u.head) (e:=(gate true u.y).seq route) h).1
  obtain ⟨r,t⟩ := wires (entered h)
  rw [←frame_add,Bool.xor_true] at r
  rw [hole_eq,(wire u b e).1,Bool.xor_true] at t
  have l : run x 91 (-43)=(!u.y) := r
  have m : run x 93 (-41)=(!u.total b) := t
  exact ⟨a,f,by rw [second,l,Bool.not_not],by cases e <;> simp [sum,adjust,toggle,m]⟩

theorem retained (h : Active u x y b) (e : Bool) :
    Held (after x e) y (Bits.mk (sum x e) (u.carry b)).code := by
  have a := route.run (issued (entered h) e)
  rw [show route.tape.length=6 by rfl,restore,(wire u b e).2,←(writes h e).2.2.2] at a
  exact a

theorem independent (h : Active u x y b) (e : Bool) :
    run (adjust (run x 93) (-41) e) 128 (-100)=sum x e ∧
    run (adjust (run x 93) (-41) e) 128 (-95)=u.carry b := by
  have a := rails (retained h e)
  unfold bits after settle at a
  exact Bits.mk.inj a

theorem normal (x : Row) : after x false=frame x 17 := original x 7

end Rule30.Two.Feedback.Five.Save.Full
