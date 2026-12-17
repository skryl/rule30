import Rule30.BobbinHingeFourth

/-! Conjugate the fourth bank by an eight-digit word. On the other three histories its descendants vanish. Fixed surrounding descendants remain. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

def undo := Fifo.Action.inv 8 guide
def block (v : Tape) := guide++v.flatMap letter++undo
def carry (z : Case) := below guide (outlet z)
def tail (z : Case) := below undo (act guide (outlet z))

private theorem inverse (z : Case) : act undo (act guide (outlet z))=outlet z := by
  let pad : Tape := if z=.down then [0,0] else []
  have l : (outlet z++pad).length=8 := by unfold pad;cases z <;> decide
  have h := (Fifo.Action.inverse guide _ 8 l).1
  rw [Fifo.Action.extend] at h
  rw [←Fifo.Action.append]
  exact List.append_inj_left h (Fifo.Action.length ..)

private theorem through (z : Case) (v : Tape) :
    Holds (act guide (outlet z)) (v.flatMap letter) (if z=.down then v else []) := by
  have h := endBank z v
  have f : act guide (outlet z)=lead z++act (below guide ((outlet z).take 6)) ((outlet z).drop 6) := by
    rw [←lead_eq,←Fifo.Action.extend,List.take_append_drop]
  rw [Holds,f,Fifo.Action.extend,Fifo.Action.below.append,h.1,h.2]
  split <;> rename_i e
  · subst z
    rw [show (outlet .down).drop 6=[] from rfl,Fifo.Action.act,Fifo.Action.act,Fifo.Action.below]
    exact ⟨rfl,rfl⟩
  rw [Fifo.Action.none]
  exact ⟨rfl,(Fifo.Drift.Sends.empty _).2⟩

theorem channel (z : Case) (v : Tape) :
    Holds (outlet z) (block v) (carry z++(if z=.down then v else [])++tail z) := by
  have q := through z v
  rw [Holds,block,Fifo.Action.append,Fifo.Action.below.product,Fifo.Action.below.product,
    Fifo.Action.append,q.1,q.2,inverse]
  exact ⟨rfl,rfl⟩


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
