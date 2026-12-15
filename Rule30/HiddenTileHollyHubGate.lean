import Rule30.HiddenTileHollyHubKeys

/-! The wire exposed after the first command is the low bit of
a ten- or twelve-cell packet. Both choices of that one bit deliver
the corresponding new slot. Neither affects the waiting pair. -/
namespace Rule30.HiddenTile.Holly.Home.Hub
open Ivy.Bud (Stored check)
open Two.Feedback.Control.Dense (Steps)
open Recurrent (frame)
def replace (x : Row) (j : Int) (b : Bool) : Row := fun k => if k=j then b else x k

def sender (d : Bool) : List Nat := [if d then 503058 else 503059]
def spins : List Nat := List.replicate 10 327684
def kind (c : Bool) (i : Value) : Nat := if c && live i then 4 else i.val%4
def size (i : Value) : Nat := if i.val%4<2 then 12 else 10
def shell (c : Bool) (i : Value) (v : Bool) : Nat :=
  [422,684,220,588,2954][kind c i]!+v.toNat

private def sendPath (c : Bool) (i : Value) : Steps :=
  [(size i,["31333","33313","33313","33331","33331"][kind c i]!)]
private def spinPath (c : Bool) (i : Value) (v : Bool) : Steps := [
  [(12,"33133"),(14,"33331"),(15,"33331"),(16,"13333"),(17,"33331"),(19,"33313"),(17,"33313"),(19,"13333"),(20,"33313"),(20,"33331")],
  [(11,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331")],
  [(12,"33331"),(11,"33331"),(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331")],
  [(12,"33331"),(11,"33331"),(14,"33313"),(15,"13333"),(14,"33331"),(15,"33331"),(16,"13333"),(17,"33331"),(19,"33313"),(17,"33313")],
  [(11,"33331"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331")],
  [(10,"33331"),(10,"31333"),(12,"33133"),(11,"33331"),(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331")],
  [(10,"33331"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331"),(21,"33313")],
  [(11,"33331"),(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331")],
  [(16,"31333"),(17,"33313"),(20,"33331"),(23,"33133"),(23,"31333"),(24,"33331"),(25,"13333"),(23,"3131131"),(20,"33313"),(20,"33331")],
  [(14,"33331"),(14,"33331"),(13,"33331"),(13,"33331"),(13,"33331"),(16,"33331"),(18,"33331"),(20,"33313"),(22,"33331"),(23,"33331")]][2*kind c i+v.toNat]!

set_option maxHeartbeats 100000000
set_option maxRecDepth 6000

theorem safe (d : Bool) : (sender d).all guard=true := by decide +revert +kernel

theorem turnable : spins.all guard=true := by
  have a := Holly.safe 0
  change (guard 327684 && true)=true at a
  have h : guard 327684=true := by simpa using a
  simp [spins,h]

theorem emits (c d : Bool) (i : Value) :
    check (size i) (shell c i (item ⟨c,d⟩ i)) (sender d)
      (sendPath c i) (width (routeIn c i)) (data (routeIn c i))=true := by
  decide +revert +kernel

theorem collects (c : Bool) (i : Value) (v : Bool) :
    check (width (routeOut i v)) (data (routeOut i v)) spins (spinPath c i v)
      (size i) (shell c i v)=true := by decide +revert +kernel

theorem position (c : Bool) (i : Value) (v : Bool) :
    0<size i ∧ (shell c i v).testBit 0=v ∧
      ∀k : Fin 12,0<k.val → (shell c i v).testBit k.val=(shell c i false).testBit k.val := by
  decide +revert +kernel

def Contact (x y : Row) (c : Bool) (i : Value) (v : Bool) :=
  Stored x (batch spins y) (size i) (shell c i v)

variable {x y : Row} {i : Value} {c d v : Bool}

theorem emit (g : Held x (batch (sender d) (batch spins y)) (routeIn c i)) :
    Contact (frame x 1) y c i (item ⟨c,d⟩ i) :=
  route (safe d) g (emits c d i)

theorem Contact.pin (g : Contact x y c i v) : x 0=v :=
  (g.word 0 (position c i v).1).symm.trans (position c i v).2.1

theorem Contact.load (g : Contact x y c i v) (b : Bool) :
    Contact (replace x 0 b) y c i b := by
  refine ⟨fun j l => ?_,fun k l => ?_⟩
  · rw [replace,if_neg (by omega),g.base _ l]
  by_cases e : k=0
  · subst k;rw [replace,if_pos (by decide),(position c i b).2.1]
  let a : Fin 12 := ⟨k,by unfold size at l;split at l <;> omega⟩
  rw [replace,if_neg (by omega),←g.word k l]
  exact ((position c i b).2.2 a (by unfold a;dsimp;omega)).trans
    ((position c i v).2.2 a (by unfold a;dsimp;omega)).symm

theorem Contact.read (g : Contact x y c i v) : Held (frame x 10) y (routeOut i v) :=
  route turnable g (collects c i v)

end Rule30.HiddenTile.Holly.Home.Hub
