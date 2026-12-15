import Rule30.TwoFiveSaveCounter

/-!
The two saved bits become the two live operands of one full adder.
Both the sum and the carry pass through separate editable writes.
Either polarity is available at the carry write. The complemented
carry gives a nonconstant feedback cycle with a constant input.
-/
namespace Rule30.Two.Feedback.Five.Save
open Recurrent
open Add (Column)
set_option Elab.async false

structure Fold where
  digit : Bool
  invert : Bool
  deriving Repr, DecidableEq

namespace Fold

def enter := Device.keys [8,2]
def swap := Device.keys [2,5,0]
def head (u : Fold) := enter.seq ((gate true u.digit).seq swap)
def device (u : Fold) := u.head.seq (Link.plain.issue u.invert)
def column (u : Fold) (v : Bits) : Column := ⟨v.lo,u.digit⟩
def total (u : Fold) (v : Bits) := (u.column v).total v.hi
def carry (u : Fold) (v : Bits) := (u.column v).carry v.hi
def update (u : Fold) (v : Bits) (e f : Bool) : Bits :=
  ⟨u.total v ^^ e,u.carry v ^^ u.invert ^^ f⟩
def next (u : Fold) (v : Bits) := u.update v false false

def literal (x : Row) := !(run x 78 (-37))
def sum (x : Row) (e : Bool) := !(adjust (run x 80) (-35) e (-35))
def mid (x : Row) (e : Bool) := settle (adjust (run x 80) (-35) e) (-35)
def seen (x : Row) (e f : Bool) : Bits := ⟨sum x e,Link.wrote (mid x e) f⟩
def after (x : Row) (e f : Bool) := Link.after (mid x e) f

theorem cost (u : Fold) : u.device.cost=27 := by
  rw [device,Device.cost_seq,Link.cost]
  rfl

theorem entry (u : Fold) (v : Bits) :
    enter.action v.code=(u.column v).middle v.hi := by
  rcases v with ⟨a,b⟩
  rcases u with ⟨d,i⟩
  decide +revert +kernel

theorem routed (u : Fold) (v : Bits) (e : Bool) :
    swap.action (out true ((u.column v).middle v.hi) u.digit e)=
      (Bits.mk (u.carry v) (u.total v ^^ e)).code := by
  rcases u with ⟨d,i⟩
  rcases v with ⟨a,b⟩
  decide +revert +kernel

theorem action (u : Fold) (v : Bits) :
    u.device.action v.code=(u.next v).code := by
  have a : u.head.action v.code=(Bits.mk (u.carry v) (u.total v ^^ false)).code := by
    rw [head,Device.apply_seq,u.entry,Device.apply_seq]
    exact u.routed v false
  rw [device,Device.apply_seq,a,Link.action]
  simp [Link.eval,Link.next,Link.trigger,next,update]

theorem value (u : Fold) (v : Bits) :
    (u.next v).lo.toNat+2*((u.next v).hi ^^ u.invert).toNat =
      v.lo.toNat+v.hi.toNat+u.digit.toNat := by
  have a := (u.column v).balance v.hi
  simp [next,update,total,carry]
  simp [column] at a
  exact a.trans (by omega)

variable {u : Fold} {x y : Row} {v : Bits}

abbrev Active (u : Fold) (x y : Row) (v : Bits) := u.device.Live x y v.code

theorem Active.started (h : u.Active x y v) :
    Live (frame x 4)
      (Control.Dense.load swap.tape (Control.Dense.load (Link.plain.issue u.invert).tape y))
      true ((u.column v).middle v.hi) u.digit := by
  have a := (Device.Live.split (d:=enter) (e:=(gate true u.digit).seq swap)
    (Device.Live.split (d:=u.head) (e:=Link.plain.issue u.invert) h).1).2
  rw [u.entry] at a
  exact (Device.Live.split a).1

theorem Active.first (h : u.Active x y v) (e : Bool) :
    bits x=v ∧ literal x=u.digit ∧ sum x e=(u.total v ^^ e) := by
  obtain ⟨a,b⟩ := wires h.started
  rw [←frame_add,Bool.xor_true] at a
  have r : answer true ((u.column v).middle v.hi) u.digit=u.total v :=
    (Full.wire (u.column v) v.hi e).1
  rw [hole_eq,r,Bool.xor_true] at b
  have l : run x 78 (-37)=(!u.digit) := a
  have m : run x 80 (-35)=(!u.total v) := b
  exact ⟨rails h,by rw [literal,l,Bool.not_not],by cases e <;> simp [sum,adjust,toggle,m]⟩

theorem Active.second (h : u.Active x y v) (e : Bool) :
    (Link.plain.issue u.invert).Live (mid x e) y (Bits.mk (u.carry v) (sum x e)).code := by
  have a := swap.run (issued h.started e)
  rw [show swap.tape.length=6 by rfl,restore,routed,←(h.first e).2.2] at a
  exact a

theorem Active.trace (h : u.Active x y v) (e f : Bool) :
    bits x=v ∧ literal x=u.digit ∧ bits (mid x e)=⟨u.carry v,sum x e⟩ ∧
    Link.input (mid x e)=u.invert ∧ seen x e f=u.update v e f := by
  obtain ⟨a,b,c⟩ := h.first e
  obtain ⟨r,s,t⟩ := Link.written (h.second e) f
  exact ⟨a,b,r,s,by rw [seen,t,c];rfl⟩

theorem Active.retained (h : u.Active x y v) (e f : Bool) :
    Held (after x e f) y (seen x e f).code := by
  have a := Link.restored (h.second e) f
  simp only [Link.next,Link.trigger,Bool.xor_false] at a
  exact a

theorem Active.fresh (h : u.Active x y v) (e f : Bool) :
    bits (after x e f)=seen x e f := rails (h.retained e f)

theorem normal (x : Row) : after x false false=frame x 27 := by
  have a : mid x false=frame x 16 := original x 6
  rw [after,a,Link.normal,←frame_add]

theorem outputs (x : Row) :
    seen x false false=⟨!(run x 80 (-35)),run x 223 (-101)⟩ := by
  have a : mid x false=frame x 16 := original x 6
  rw [seen,a]
  simp only [Link.wrote,sum,adjust,Bool.false_eq_true,if_false]
  unfold frame
  rw [translate,←run_add]
  rfl

end Fold
end Rule30.Two.Feedback.Five.Save
