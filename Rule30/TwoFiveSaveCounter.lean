import Rule30.TwoFiveSaveAdd

/-!
A persistent two-bit register. At each operation the low output
is first written to a physical XOR gate. Its actual value then arms
the high update. Both outputs return to the next operation, including
when either written site or both are changed.
-/
namespace Rule30.Two.Feedback.Five.Save
open Recurrent
set_option Elab.async false

structure Op where
  link : Link
  low : Bool
  high : Bool
  deriving Repr, DecidableEq

namespace Op

def idle : Op := ⟨.plain,false,false⟩
def up : Op := ⟨.up,true,false⟩
def down : Op := ⟨.down,true,false⟩

def issued (u : Op) := (u.link.issue u.low).seq (Link.plain.issue u.high)
def first (u : Op) (v : Bits) (e : Bool) := v.lo ^^ u.low ^^ e
def beginHigh (u : Op) (v : Bits) (e : Bool) := u.link.next v (u.first v e)
def write (u : Op) (v : Bits) (e f : Bool) : Bits :=
  ⟨u.first v e,(u.beginHigh v e).lo ^^ u.high ^^ f⟩
def next (u : Op) (v : Bits) := u.write v false false

def seen (x : Row) (e f : Bool) : Bits := ⟨Link.wrote x e,Link.wrote (Link.after x e) f⟩
def after (x : Row) (e f : Bool) := Link.after (Link.after x e) f

theorem cost (u : Op) : u.issued.cost=22 := by
  rw [issued,Device.cost_seq,Link.cost,Link.cost]

theorem action (u : Op) (v : Bits) : u.issued.action v.code=(u.next v).code := by
  rw [issued,Device.apply_seq,Link.action,Link.action]
  simp [Link.eval,Link.next,Link.trigger,next,write,first,beginHigh]

theorem identity (v : Bits) : idle.next v=v := by
  simp [idle,next,write,first,beginHigh,Link.next,Link.trigger]

theorem increment (v : Bits) : (up.next v).value=(v.value+1)%4 := by
  rcases v with ⟨a,b⟩
  decide +revert +kernel

theorem decrement (v : Bits) : (down.next v).value=(v.value+3)%4 := by
  rcases v with ⟨a,b⟩
  decide +revert +kernel

theorem onto (u : Op) (v w : Bits) :
    u.write v (w.lo ^^ u.first v false)
      (w.hi ^^ ((u.beginHigh v (w.lo ^^ u.first v false)).lo ^^ u.high))=w := by
  have z (a b : Bool) : (a ^^ (b ^^ a))=b := by cases a <;> cases b <;> decide
  rw [write,z]
  simp only [first,Bool.xor_false,z]

theorem injective (u : Op) (v w : Bits) : u.next v=u.next w ↔ v=w := by
  rcases u with ⟨m,a,b⟩
  rcases v with ⟨i,j⟩
  rcases w with ⟨p,q⟩
  cases m <;> decide +revert +kernel

variable {u : Op} {x y : Row} {v : Bits}

abbrev Active (u : Op) (x y : Row) (v : Bits) := u.issued.Live x y v.code

theorem Active.low (h : u.Active x y v) :
    (u.link.issue u.low).Live x (Control.Dense.load (Link.plain.issue u.high).tape y) v.code :=
  (Device.Live.split h).1

theorem Active.high (h : u.Active x y v) (e : Bool) :
    (Link.plain.issue u.high).Live (Link.after x e) y (u.beginHigh v e).code := by
  have a := Link.restored h.low e
  rw [(Link.written h.low e).2.2] at a
  exact a

theorem Active.trace (h : u.Active x y v) (e f : Bool) :
    bits x=v ∧ Link.input x=u.low ∧ Link.input (Link.after x e)=u.high ∧
    bits (Link.after x e)=u.link.next v (Link.wrote x e) ∧
    seen x e f=u.write v e f := by
  obtain ⟨a,b,c⟩ := Link.written h.low e
  obtain ⟨p,q,r⟩ := Link.written (h.high e) f
  exact ⟨a,b,q,by rw [p,c];rfl,by rw [seen,c,r];rfl⟩

theorem Active.retained (h : u.Active x y v) (e f : Bool) :
    Held (after x e f) y (seen x e f).code := by
  have a := Link.restored (h.high e) f
  rw [seen,(Link.written h.low e).2.2]
  simp only [after,Link.next,Link.trigger,Bool.xor_false,beginHigh,first] at a ⊢
  exact a

theorem Active.fresh (h : u.Active x y v) (e f : Bool) :
    bits (after x e f)=seen x e f := rails (h.retained e f)

theorem Active.replay (h : u.Active x y v) (w : Bits) :
    ∃ e f : Bool, seen x e f=w ∧ Held (after x e f) y w.code := by
  have a := u.onto v w
  let e := w.lo ^^ u.first v false
  let f := w.hi ^^ ((u.beginHigh v e).lo ^^ u.high)
  have r : seen x e f=w := (h.trace e f).2.2.2.2.trans a
  exact ⟨e,f,r,by rw [←r];exact h.retained e f⟩

theorem normal (x : Row) : after x false false=frame x 22 := by
  rw [after,Link.normal,Link.normal,←frame_add]

theorem literals (h : u.Active x y v) :
    run x 13 (-7)=u.low ∧ run x 156 (-73)=u.high := by
  obtain ⟨_,a,b,_⟩ := h.trace false false
  rw [Link.normal,Link.input] at b
  unfold frame at b
  rw [translate,←run_add] at b
  exact ⟨a,b⟩

theorem outputs (x : Row) : seen x false false=⟨run x 15 (-5),run x 158 (-71)⟩ := by
  rw [seen,Link.normal]
  simp only [Link.wrote,adjust,Bool.false_eq_true,if_false]
  unfold frame
  rw [translate,←run_add]
  rfl

theorem Active.physical (h : u.Active x y v) :
    Held (frame x 22) y (u.next v).code ∧
    run x 286 (-130)=run x 15 (-5) ∧ run x 286 (-125)=run x 158 (-71) := by
  have q := h.retained false false
  rw [normal] at q
  have a := rails q
  rw [outputs,bits] at a
  unfold frame at a
  rw [(h.trace false false).2.2.2.2] at q
  exact ⟨q,Bits.mk.inj a⟩

end Op
end Rule30.Two.Feedback.Five.Save
