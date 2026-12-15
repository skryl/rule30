import Rule30.HiddenTileIvyBud

/-! The standard reset to slot zero leaves a hidden conjunction
of the actual launch and the retained bit immediately to its east. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Two.Feedback Two.Feedback.Control
open Recurrent (frame frame_add)
open Willow (Slot encode older newer)
open Routing.Op (LeftEq)

def product (i : Slot) := older i && newer i
def reset (b : Bool) := if b then 15438 else 590
def resetCodes := [340051,265886,136046,140453,498265,140453,498265,140453,
  455382,140453,137319,140453]
def paths (i : Slot) : Dense.Steps := [
  [(19,"33331"),(21,"33313"),(23,"33133"),(22,"33133"),(21,"33331"),(19,"33331"),
   (19,"33331"),(16,"33331"),(16,"33331"),(17,"33331"),(16,"33331"),(14,"33331")],
  [(16,"33331"),(15,"33331"),(17,"13333"),(18,"33331"),(20,"33133"),(20,"33331"),
   (23,"31333"),(23,"33313"),(25,"33133"),(25,"33313"),(26,"33331"),(26,"33331")],
  [(18,"33313"),(17,"33331"),(18,"33313"),(20,"33331"),(20,"33331"),(20,"33313"),
   (19,"33331"),(16,"33331"),(16,"33331"),(17,"33331"),(16,"33331"),(14,"33331")],
  [(20,"33331"),(21,"33331"),(20,"33331"),(22,"33313"),(25,"33133"),(28,"33133"),
   (26,"33331"),(27,"33331"),(30,"33331"),(26,"33331"),(24,"33331"),(25,"33331")]][i.val]!

def clear : Twig.Map := fun _ => 0
def Residue (x y : Row) (b : Bool) := Stored x y 14 (reset b)

variable {x y : Row} {n : Nat} {i : Slot} {b : Bool}

set_option maxHeartbeats 16000000
set_option maxRecDepth 6000

theorem resetCodes.safe : resetCodes.all Dense.safe=true := by decide +kernel

theorem resetCodes.checked (i : Slot) :
    check 14 (reset (product i)) resetCodes (paths i) 18 (release i)=true := by
  decide +revert +kernel

theorem resetCodes.load (y : Row) :
    Dense.load resetCodes y=Dense.load cmds (Willow.static (returnTo clear) y) := by
  rw [Willow.static,show Five.Maps.compile (returnTo clear)=[0,4,4,6,8] by decide +kernel]
  rfl

theorem Residue.packet (g : Residue x y b) : Five.Held x y (encode 0) :=
  Stored.packet g _ (by decide) ((by decide : ∀a : Bool,
    Packet.agree 8 (reset a) (Five.packet (encode 0))=true) b)

theorem Residue.hidden (g : Residue x y b) : x 10=b := by
  have q := g.word 10 (by decide)
  rw [Int.zero_add] at q
  apply q.symm.trans
  cases b <;> decide

theorem flight (g : Flight x n i clear y) :
    Residue (Fir.view (run x (1446+10*n)) (↑n-1023)) y (product i) := by
  have a : Stored (port (releaseAt x) n) (Dense.load resetCodes y) 18 (release i) := by
    rw [resetCodes.load]
    exact ⟨g.launch.receive.1,g.launch.receive.2⟩
  have z := Stored.route resetCodes.safe a (resetCodes.checked i)
  have d : frame (port (releaseAt x) n) 12=
      Fir.view (run x (1446+10*n)) (↑n-1023) := by
    funext k
    rw [frame,port.actual,releaseAt,Fir.view_run,←run_add,Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1 <;> omega
  rw [show resetCodes.length=12 by decide,d] at z
  exact z

end Rule30.HiddenTile.Ivy.Bud
