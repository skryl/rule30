import Rule30.TwoFiveAddWrite

/-!
Ten 19-bit commands implement a full adder on arbitrary packet
continuations. X and Y occupy one bit each. The Y ray becomes the
sum four ticks later. A localized edit of that sum complements
the carry that will be used by the next column.
-/
namespace Rule30.Two.Feedback.Five.Add
open Recurrent Control
open Write (label)
set_option Elab.async false

structure Column where
  x : Bool
  y : Bool
  deriving DecidableEq, Repr

def left (x : Row) := !(run x 26 (-13))
def pivot (x : Row) := run x 31 (-8)
def right (x : Row) := run x 78 (-37)
def result (x : Row) := run x 82 (-33)
def swap (x : Row) (e : Bool) := if e then toggle (run x 82) (-33) else run x 82
def finish (z : Row) : Row := fun j => run z 48 (j-60)

namespace Column

def carry (u : Column) (b : Bool) := (u.x && b) || ((u.x ^^ b) && u.y)
def total (u : Column) (b : Bool) := (u.x ^^ b ^^ u.y)
def head (u : Column) := Fourth.raw 1 (!u.x)
def device (u : Column) := u.head.seq (Write.gate u.y)
def middle (u : Column) (b : Bool) := u.head.action (label b)
def entry (b : Bool) : State := if b then 3 else 1

theorem balance (u : Column) (b : Bool) :
    (u.total b).toNat+2*(u.carry b).toNat=u.x.toNat+u.y.toNat+b.toNat := by
  rcases u with ⟨x,y⟩
  cases x <;> cases y <;> cases b <;> decide

theorem cost (u : Column) : u.device.cost=10 := rfl

theorem halves (u : Column) (b : Bool) :
    Write.odd (u.middle b)=(u.x ^^ b) ∧ Write.carry (u.middle b) u.y=u.carry b := by
  rcases u with ⟨x,y⟩
  decide +revert +kernel

theorem action (u : Column) (b : Bool) : u.device.action (label b)=label (u.carry b) :=
  congrArg label (u.halves b).2

theorem law (u : Column) (b : Bool) :
    let r := Fourth.flags 1 (entry b)
    ((!u.x) ^^ r.a ^^ r.b ^^ r.c ^^ r.d)=(u.x ^^ b) := by
  rcases u with ⟨x,y⟩
  decide +revert +kernel

theorem identity (b : Bool) : label b=Fourth.packetCode 1 (entry b) := by cases b <;> rfl

variable {x y : Row} {b : Bool} {u : Column}

theorem pivot_read (h : u.head.Live x y (label b)) : left x=u.x ∧ pivot x=(u.x ^^ b) := by
  rw [identity] at h
  obtain ⟨a,k,l,g,t⟩ := Fourth.digit (p:=1) (d:= !u.x) h
  rw [g,l,k,law] at t
  rw [Fourth.source,show decide ((1:Fourth.Stage)=0)=false by decide,Bool.xor_false] at a
  rw [Fourth.read,show Fourth.sign 1 3=false by decide,Bool.xor_false,Fourth.ray] at t
  unfold frame at t
  rw [
    translate,←run_add] at t
  exact ⟨by change (!(frame x 2 (-1)))=_;rw [a,Bool.not_not],t⟩

theorem tail (h : u.device.Live x y (label b)) :
    Write.Live (frame x 5) y (u.middle b) u.y := (Device.Live.split h).2

theorem shift (x : Row) (j : Int) :
    Write.hole (frame x 5) j=run x 82 (j-36) := by
  rw [Write.hole,←frame_add]
  unfold frame
  rw [translate,←run_add]
  congr 1 <;> omega

theorem digits (h : u.device.Live x y (label b)) :
    left x=u.x ∧ pivot x=(u.x ^^ b) ∧ right x=u.y ∧ result x=(pivot x ^^ right x) := by
  obtain ⟨a,c⟩ := pivot_read (u:=u) (Device.Live.split h).1
  obtain ⟨r,d⟩ := Write.wires (tail h)
  rw [←frame_add] at r
  rw [shift,(u.halves b).1] at d
  have w : right x=u.y := r
  exact ⟨a,c,w,by rw [w,c];exact d⟩

theorem answer (h : u.device.Live x y (label b)) : result x=u.total b := by
  obtain ⟨_,a,c,d⟩ := digits h
  rw [d,a,c,total]

theorem shifted (x : Row) (e : Bool) :
    Write.flip (frame x 5) e=fun a => swap x e (a-36) := by
  funext a
  cases e <;> simp only [Write.flip,swap,if_true,Bool.false_eq_true,if_false,toggle,shift,
    show (a-36= -33)=(a=3) by apply propext;omega]

theorem moved (x : Row) (e : Bool) : Write.resume (frame x 5) e=finish (swap x e) := by
  funext j
  rw [Write.resume,frame]
  unfold Write.exit
  rw [shifted,translate,←run_add,translate,finish]
  congr 1 <;> omega

theorem changed (h : u.device.Live x y (label b)) (e : Bool) :
    Held (finish (swap x e)) y (label (u.carry b ^^ e)) := by
  have a := Write.issued (tail h) e
  rwa [moved,(u.halves b).2] at a

theorem one (x : Row) (j : Int) : swap x true j≠run x 82 j ↔ j= -33 :=
  Recurrent.toggle_one _ _ _

theorem raw (h : u.device.Live x y (label b)) (e : Bool) :
    swap x e (-33)=(u.total b ^^ e) := by
  rw [←answer h]
  cases e <;> simp [swap,toggle,result]

theorem propagates (h : u.device.Live x y (label b)) (e : Bool) (ne : u.x≠u.y) :
    Held (finish (swap x e)) y (label (!(swap x e (-33)))) := by
  rw [raw h]
  have t : (!(u.total b ^^ e))=(u.carry b ^^ e) := by
    unfold total carry
    cases h1 : u.x <;> cases h2 : u.y <;> cases e <;> cases b <;> simp_all
  rw [t]
  exact changed h e

end Column
end Rule30.Two.Feedback.Five.Add
