import Rule30.ForwardLoomBobbinCubicRoute
import Rule30.CyclicScanBobbinCircuitBoard

/-! Two X/Y registers at fixed locations in a nine-record program.
At a neutral cursor every control and register is renewed, with
the two registers complemented. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Release
open HiddenTile.Ivy.Fifo (Word line)
open Circuit (draw drawing)
set_option Elab.async false

abbrev Gate := Fin 16

def verdict (g : Gate) (a b : Bool) := g.val.testBit (2*a.toNat+b.toNat)

def control (g : Gate) : Tape × Digit × Tape :=
  [ ([2,0],0,[0,2,0,0]), ([0,0],2,[0,1,1,1]),
    ([1,0],1,[1,0,0,0]), ([2,1],1,[1,1,0,0]),
    ([2,2],2,[2,2,0,0]), ([1,1],1,[2,1,0,0]),
    ([2,2],2,[2,0,2,0]), ([1,0],2,[1,1,1,1]),
    ([2,0],2,[1,0,0,0]), ([1,1],1,[1,0,0,0]),
    ([1,1],1,[2,0,1,1]), ([0,1],1,[0,1,1,0]),
    ([1,1],1,[0,0,0,1]), ([1,0],1,[2,1,0,0]),
    ([1,0],1,[0,1,0,1]), ([1,0],2,[1,0,1,1]) ][g.val]!

def rev (p : Bool) (r : Digit) : Digit := if p then [0,2,1,3,4][r.val]! else r
def left (g : Gate) (p : Bool) := (control g).1.map (rev p)
def middle (g : Gate) (p : Bool) := rev p (control g).2.1
def right (g : Gate) (p : Bool) := (control g).2.2.map (rev p)
def data (a : Bool) : Digit := if a then 2 else 1
def slot (a : Bool) := if a then Y else X

def card (g : Gate) (p a b : Bool) :=
  left g p ++ [data a, middle g p, data b] ++ right g p

def raw (u : Tape) : Word := u.flatMap fun r => draw r true

theorem size (u : Tape) : (raw u).length=5*u.length := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    rw [raw,List.flatMap_cons,←raw,List.length_append,draw,List.length_ofFn,
      ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem scanned (u : Tape) : scan 0 (raw u)=⟨0,u⟩ := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    rw [raw,List.flatMap_cons,←raw,scan.append,drawing]
    exact congrArg (pre [r]) ih

theorem format (g : Gate) (p a b : Bool) :
    raw (card g p a b)=raw (left g p) ++ slot a ++ raw [middle g p] ++
      slot b ++ raw (right g p) := by
  have x (c : Bool) : draw (data c) true=slot c := by cases c <;> rfl
  simp only [card,raw,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,x]

theorem widths (g : Gate) (p : Bool) :
    (left g p).length=2 ∧ (right g p).length=4 := by decide +revert +kernel

theorem width (g : Gate) (p a b : Bool) :
    (raw (card g p a b)).length=45 := by
  rw [size,card,List.length_append,List.length_append,(widths g p).1,(widths g p).2]
  rfl

set_option maxHeartbeats 2000000 in
theorem refresh (g : Gate) (p a b : Bool) :
    children (card g p a b)=raw (card g (!p) (!a) (!b)) := by
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Release
