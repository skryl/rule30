import Rule30.HiddenTileIvySummit

/-! A direct two-cell input. The existing ten commands accept
four other words whose only variable bits are 0 and 1. -/
namespace Rule30.HiddenTile.Ivy.Literal
open Willow (Slot older newer)
open Two.Feedback
open Routing.Op (LeftEq)
open Recurrent (frame)

def code (i : Slot) := 60+(older i).toNat+2*(newer i).toNat
def keys : Five.Maps.Program := [0,0,3,6,1]
def cmds := [136046,140453,136046,140453,495631,140453,455382,140453,140453,140453]
def plans (i : Slot) : Control.Dense.Steps := [
  [(9,"33313"),(9,"33313"),(9,"1133311"),(11,"13333"),(11,"33331"),(11,"33331"),(10,"3131311"),(8,"33313"),(8,"33331"),(10,"33331")],
  [(9,"31333"),(8,"33331"),(10,"33331"),(10,"33331"),(9,"33331"),(9,"33331"),(12,"33313"),(14,"33313"),(13,"33331"),(16,"33133")],
  [(10,"33133"),(8,"33313"),(8,"33133"),(9,"33313"),(10,"33331"),(10,"33133"),(10,"33331"),(10,"33331"),(12,"31333"),(12,"33331")],
  [(8,"33331"),(10,"33331"),(12,"31333"),(15,"33313"),(16,"1133131"),(17,"31333"),(20,"33133"),(22,"33331"),(23,"33331"),(23,"33313")]][i.val]!

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem library : Five.Maps.compile Twig.inMap=keys := by decide +kernel
theorem safe : cmds.all Control.Dense.safe=true := by decide +kernel
theorem checked (i : Slot) : Five.check (Twig.first i) cmds (plans i) 8 (code i)=true := by
  decide +revert +kernel

theorem enter {x y : Row} {i : Slot}
    (g : LeftEq x (Willow.static Twig.inMap y)) (v : Packet.Has x 0 8 (code i)) :
    Five.Held (frame x 10) y (Twig.first i) := by
  rw [Willow.static,library] at g
  exact Five.run_all (qs:=cmds) (y:=y) safe g v (checked i)

theorem bits (i : Slot) :
    (code i).testBit 0=older i ∧ (code i).testBit 1=newer i ∧
    ∀u : Fin 8,2≤u.val → (code i).testBit u.val=(60:Nat).testBit u.val := by
  decide +revert

end Rule30.HiddenTile.Ivy.Literal
