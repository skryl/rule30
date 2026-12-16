import Rule30.TagRelayApexCrossMessage
import Rule30.HiddenTileHollyFourCore
import Rule30.HiddenTileRestartInverse

/-! All sixteen receiver messages enter the Holly Four orbit.
The shared western pair 01 takes one tick before the first
19-bit command. No bits to the east of the message are needed. -/
namespace Rule30.TagRelay.Apex.Cross
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Four (Nibble Store shell span)
open HiddenTile.Ivy.Bud (Stored check)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Fir (view)
open Routing.Op (LeftEq)
open Recurrent (frame)

def arrive (i : Nibble) : Nibble := [6,0,3,7,12,1,5,15,14,11,10,2,13,9,8,4][i.val]!
def land := 453069::List.replicate 12 431285
def padded (i : Nibble) := evolve (join 1 2 2 (message i)) 1
def supply (y : Row) : Row := fun j =>
  if j< -2 then Restart.under (fun _ => 2) (-1) 1 (view (batch land y) 1) j else (2:Nat).testBit (j+2).toNat

private def inPlan (i : Nibble) : Two.Feedback.Control.Dense.Steps := [
  [(37,"31333"),(35,"13333"),(34,"13333"),(33,"1133131"),(37,"33133"),(35,"13333"),(37,"31333"),
   (38,"13333"),(39,"13333"),(40,"13333"),(40,"33331"),(38,"13333"),(37,"13333")],
  [(40,"31333"),(41,"13333"),(40,"13333"),(41,"31333"),(42,"31333"),(45,"31333"),(48,"13333"),
   (49,"13333"),(48,"33331"),(49,"31333"),(47,"13333"),(44,"13333"),(42,"13333")],
  [(39,"13333"),(36,"13333"),(35,"13333"),(35,"13333"),(35,"13333"),(36,"13333"),(35,"13333"),
   (33,"13333"),(31,"13333"),(33,"13333"),(31,"13333"),(32,"13333"),(32,"13333")],
  [(36,"33133"),(38,"33133"),(39,"13333"),(40,"13333"),(40,"33133"),(41,"13333"),(41,"13333"),
   (39,"13333"),(41,"13333"),(42,"31333"),(41,"13333"),(40,"13333"),(39,"13333")],
  [(38,"13333"),(39,"31333"),(40,"13333"),(40,"13333"),(42,"31333"),(39,"13333"),(39,"31333"),
   (38,"13333"),(36,"1131133"),(35,"13333"),(35,"33331"),(32,"13333"),(31,"13333")],
  [(38,"33313"),(40,"13333"),(42,"33133"),(43,"13333"),(46,"33133"),(46,"13333"),(46,"13333"),
   (45,"13333"),(45,"31333"),(44,"13333"),(44,"33331"),(42,"13333"),(44,"13333")],
  [(40,"13333"),(40,"13333"),(41,"13333"),(39,"13333"),(38,"13333"),(37,"13333"),(38,"13333"),
   (39,"13333"),(43,"31333"),(42,"13333"),(42,"33313"),(42,"13333"),(41,"13333")],
  [(40,"13333"),(39,"13333"),(41,"13333"),(39,"13333"),(40,"13333"),(38,"13333"),(40,"13333"),
   (42,"13333"),(43,"13333"),(45,"31333"),(44,"13333"),(45,"13333"),(43,"13333")],
  [(40,"13333"),(40,"13333"),(41,"13333"),(42,"13333"),(42,"13333"),(42,"33313"),(41,"13333"),
   (41,"13333"),(43,"33313"),(46,"33133"),(45,"13333"),(46,"13333"),(49,"13333")],
  [(37,"13333"),(36,"13333"),(40,"33133"),(39,"13333"),(38,"33331"),(40,"13333"),(40,"13333"),
   (37,"13333"),(39,"31333"),(40,"33331"),(39,"33313"),(39,"13333"),(37,"13333")],
  [(41,"13333"),(43,"33331"),(44,"13333"),(47,"13333"),(48,"13333"),(48,"13333"),(51,"13333"),
   (53,"31333"),(55,"33133"),(56,"13333"),(56,"13333"),(58,"33331"),(59,"13333")],
  [(41,"31333"),(42,"31333"),(43,"13333"),(45,"13333"),(45,"13333"),(44,"13333"),(46,"13333"),
   (47,"33331"),(47,"33133"),(44,"13333"),(42,"13333"),(44,"13333"),(45,"33313")],
  [(37,"13333"),(39,"13333"),(39,"13333"),(38,"13333"),(34,"13333"),(37,"33133"),(35,"33331"),
   (30,"33331"),(31,"31333"),(33,"13333"),(32,"13333"),(34,"13333"),(35,"13333")],
  [(35,"13333"),(32,"13333"),(34,"31333"),(34,"13333"),(36,"13333"),(35,"33331"),(35,"13333"),
   (36,"13333"),(38,"33331"),(37,"13333"),(39,"31333"),(40,"33331"),(39,"33313")],
  [(39,"13333"),(40,"13333"),(40,"31333"),(42,"13333"),(42,"13333"),(41,"13333"),(42,"33313"),
   (44,"31333"),(43,"13333"),(41,"13333"),(40,"13333"),(39,"13333"),(40,"33331")],
  [(40,"33331"),(42,"13333"),(41,"13333"),(43,"13333"),(42,"13333"),(42,"13333"),(44,"31333"),
   (46,"31333"),(45,"13333"),(45,"13333"),(48,"13333"),(49,"13333"),(50,"13333")]][i.val]!

set_option maxRecDepth 12000
set_option maxHeartbeats 160000000

theorem arrive_injective (i j : Nibble) : arrive i=arrive j ↔ i=j := by decide +revert +kernel

theorem land_safe : land.all guard=true := by
  have a : guard 453069=true := by decide +kernel
  have b : guard 431285=true := by
    have h := Home.Four.advanceSafe
    change (guard 431285 && true)=true at h
    simpa using h
  simp [land,a,b]

private theorem checked (i : Nibble) :
    check (span (arrive i)) (shell (arrive i)) land (inPlan i) 38 (padded i)=true :=
  by decide +revert +kernel

variable {x y : Row} {i : Nibble}

theorem first_tick (g : LeftEq x (supply y)) (h : Has x 0 38 (message i)) :
    Stored (view (run x 1) (-1)) (batch land y) 38 (padded i) := by
  have w : Has x (-2) 2 2 := by
    intro r l
    rw [g _ (by omega),supply,if_neg (by omega)]
    congr 1;omega
  constructor
  · have z := Restart.realized (x:=x) (t:=0) (d:=1) (j:= -1) (c:=fun _ => 2)
      (y:=view (batch land y) 1) (by
        intro j l;rw [run,g _ (by omega),supply,if_pos (by omega)]) (by
        intro t l r u
        rw [show t=0 by omega,Nat.add_zero,Ruler.origin]
        exact (w _ u).symm)
    intro j l
    rw [view,←Nat.zero_add 1,z _ (by omega),view]
    congr 1;omega
  have q := (w.append h).after (m:=38) 1 (by decide)
  intro r l
  rw [view,Int.zero_add]
  exact q r l

theorem landed (g : LeftEq x (supply y)) (h : Has x 0 38 (message i)) :
    Store (view (run x 170) (-79)) y (arrive i) := by
  have w := Holly.route land_safe (first_tick g h) (checked i)
  have e : frame (view (run x 1) (-1)) land.length=view (run x 170) (-79) := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view,show land.length=13 from rfl]
    congr 1 <;> omega
  rwa [e] at w

end Rule30.TagRelay.Apex.Cross
