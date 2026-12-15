import Rule30.CompassQueueFlareGroveCount
import Rule30.CompassQueueFlareCutSlot

/-! One fixed pair of exteriors. The only data-dependent
operation is copying the first flag and complementing each later one.
The number and spacing of the periodic blocks use the length alone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}

def parse : Word → Word
  | _::_::b::_::_::_::rest => b::parse rest
  | _ => []

def head (w : Word) := w.headD false
def fields (d : Nat) (w : Word) :=
  w.tail.map Bool.not ++ List.replicate (base d-2^d) true
def pack (d : Nat) (w : Word) := tape (head w) (fields d w) true

def translate (u : Word) :=
  let n := u.length/12
  pack n.log2 (parse (u.drop (6*n)))

private def bindRow (c : Encoding) (f : Word → Word) : Encoding where
  left := c.left
  right := c.right
  start u := c.start (f u)
  data u := c.data (f u)

private theorem bound (c : Encoding) (f : Word → Word) (u : Word) :
    (bindRow c f).row u=c.row (f u) := rfl

def code := bindRow Cut.Double.install translate

theorem parsed (w : Word) : parse (rack w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change b::parse (rack w)=_
    rw [ih]

theorem prepared (h : w.length=2^d) :
    translate (input d w)=pack d w := by
  simp only [translate,length _ h,show 12*2^d/12=2^d by omega,Nat.log2_two_pow]
  rw [input,show 6*2^d=(stem (2*2^d)).length by rw [stemLength];omega,
    List.drop_left,parsed]

theorem installed (h : w.length=2^d) :
    code.row (input d w)=Cut.Double.install.row (pack d w) := by
  rw [code,bound,prepared h]

theorem form (d : Nat) (w : Word) : Form (pack d w) :=
  ⟨_,_,_,rfl⟩

theorem count (h : w.length=2^d) : (fields d w).length+1=base d := by
  simp only [fields,List.length_append,List.length_map,List.length_tail,
    h,List.length_replicate]
  have l := enough d
  have u := depth d
  omega

theorem scaleAt (h : w.length=2^d) : size (pack d w)=base d := by
  rw [pack,scale,count h]

private theorem dimensions (c : Encoding) (f : Word → Word) (u : Word) (k : Nat) :
    (bindRow c f).left.bits.length=143 ∧ (bindRow c f).right.bits.length=1 ∧
    (bindRow c f).start u=9 ∧ ((bindRow c f).data u).length=k ↔
    c.left.bits.length=143 ∧ c.right.bits.length=1 ∧
    c.start (f u)=9 ∧ (c.data (f u)).length=k := Iff.rfl

theorem budget (h : w.length=2^d) :
    code.left.bits.length=143 ∧ code.right.bits.length=1 ∧
    code.start (input d w)=9 ∧ (code.data (input d w)).length=1435+3212*base d := by
  rw [code,dimensions,prepared h,←scaleAt h]
  exact Cut.Double.budget (form d w)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
