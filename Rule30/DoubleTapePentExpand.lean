import Rule30.DoubleTapePentArrival

/-!
Each of five certified packets widens over a common list of
35 commands. A seven-cell suffix separates the stock and packet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Two.Feedback Control Routing.Op Ruler
open Quad (shield cells)
set_option Elab.async false

def encode (q : State) : Five.State := [2,3,4,1,0][q.val]!
def decode (s : Five.State) : State := [4,3,0,1,2][s.val]!
def commands := [456083,265539,362269,395821,468716,109790,366472,124150,434903,404142,281861,137534,311164,370400,487888,407945,141209,444304,278710,158102,301644,377410,352179,61893,389899,283646,479789,287119,318343,404658,350712,378631,167587,326708,64811]
def length (q : State) := [64,53,58,54,53][q.val]!
def expanded (q : State) := [6762830237992197440,7593492896783680,17454550738738496,1115178816838976,1843201846877504][q.val]!
def fill (d : Nat) (y : Row) : Row := fun i =>
  if i< -7 then Quad.base d y (i-52) else (110:Nat).testBit (i+7).toNat
def supply (d : Nat) (y : Row) := Dense.load commands (fill d y)

theorem encode_decode (s : Five.State) : encode (decode s)=s := by decide +revert +kernel
theorem decode_encode (q : State) : decode (encode q)=q := by decide +revert +kernel

private def plans (q : State) : Dense.Steps :=
  [[(9,"33331"),(11,"13333"),(11,"13333"),(13,"13333"),(15,"31333"),(15,"13333"),(18,"31333"),(19,"33133"),(22,"31333"),(25,"33313"),(26,"13333"),(27,"31333"),(31,"31333"),(33,"13333"),(32,"13333"),(34,"13333"),(38,"33133"),(41,"13333"),(42,"31333"),(42,"13333"),(41,"33313"),(42,"13333"),(45,"13333"),(43,"13333"),(43,"13333"),(46,"13333"),(45,"31333"),(48,"13333"),(50,"31333"),(50,"13333"),(52,"13333"),(55,"33133"),(58,"33331"),(61,"13333"),(64,"33331")],
   [(8,"13333"),(9,"31333"),(11,"31333"),(14,"31333"),(16,"33313"),(17,"13333"),(18,"13333"),(19,"13333"),(21,"13333"),(23,"31333"),(26,"33133"),(27,"13333"),(27,"31333"),(27,"31333"),(31,"33313"),(32,"13333"),(33,"31333"),(34,"13333"),(35,"33133"),(37,"13333"),(39,"31333"),(43,"13333"),(41,"33331"),(41,"31333"),(44,"33133"),(45,"13333"),(47,"33331"),(49,"13333"),(50,"13333"),(52,"13333"),(54,"33313"),(56,"13333"),(56,"13333"),(56,"13333"),(53,"13333")],
   [(12,"31333"),(13,"13333"),(14,"13333"),(15,"13333"),(18,"13333"),(19,"13333"),(22,"13333"),(25,"13333"),(28,"33331"),(28,"33331"),(27,"13333"),(28,"31333"),(30,"31333"),(31,"13333"),(32,"13333"),(34,"31333"),(37,"13333"),(40,"31333"),(40,"13333"),(41,"13333"),(43,"33133"),(43,"33133"),(44,"13333"),(47,"13333"),(50,"31333"),(46,"13333"),(47,"1133311"),(49,"13333"),(51,"13333"),(51,"33313"),(53,"33331"),(54,"13333"),(55,"13333"),(56,"13333"),(58,"13333")],
   [(10,"13333"),(11,"13333"),(12,"13333"),(13,"13333"),(15,"13333"),(17,"13333"),(18,"13333"),(19,"33133"),(23,"33313"),(25,"13333"),(27,"31333"),(25,"33133"),(27,"13333"),(29,"31333"),(29,"13333"),(30,"13333"),(32,"33133"),(33,"13333"),(36,"33133"),(38,"13333"),(39,"33133"),(41,"31333"),(43,"31333"),(44,"33331"),(44,"13333"),(44,"13333"),(46,"31333"),(48,"33313"),(49,"31333"),(53,"13333"),(56,"13333"),(52,"13333"),(52,"13333"),(54,"13333"),(54,"31333")],
   [(10,"33313"),(11,"31333"),(14,"33133"),(15,"33133"),(16,"13333"),(18,"13333"),(21,"13333"),(23,"13333"),(22,"31333"),(23,"13333"),(24,"13333"),(26,"13333"),(28,"13333"),(31,"33331"),(32,"33133"),(33,"33313"),(35,"31333"),(34,"13333"),(36,"31333"),(38,"13333"),(38,"13333"),(39,"31333"),(40,"33331"),(42,"31333"),(43,"33331"),(48,"33331"),(48,"13333"),(49,"13333"),(50,"13333"),(51,"33331"),(52,"33331"),(52,"13333"),(53,"13333"),(50,"13333"),(53,"33133")]][q.val]!

theorem safe : commands.all Dense.safe=true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem tested (q : State) :
    Three.Cards.check (length q) (expanded q) commands (plans q)
      8 (Five.packet (encode q))=true := by
  decide +revert +kernel

def Impact (d : Nat) (x y : Row) (q : State) :=
  (∀ i< -54, x i=fill d y (i+54)) ∧ Fits x (-54) (length q) (expanded q)

variable {d n : Nat} {q : State} {x y : Row}

theorem supply.pins (d : Nat) (h : Pins x n y) :
    Pins (supply d x) (613+cells d+n) (supply d y) := by
  have f : Pins (fill d x) (cells d-52+n) (fill d y) := by
    intro j lo hi
    rw [fill,fill]
    split
    · exact Receiver.Wave.Dispatch.Loop.load.pins _ _ _ (Quad.space d) h (j-52)
        (by unfold Quad.cells at *;omega) (by omega)
    rfl
  have a := Dense.pins safe f
  rwa [show 613+cells d+n=19*commands.length+(cells d-52+n) by
    rw [show commands.length=35 by rfl];unfold Quad.cells;omega]

theorem opening (h : Five.Held x (supply d y) (encode q)) :
    Impact d (Five.Guarded.after x 455 611) y q := by
  obtain ⟨a,f⟩ := Three.Cards.run_all (y:=fill d y) (ps:=plans q)
    safe h.base h.data (tested q)
  constructor
  · intro i hi
    have e := a (i+54) (by omega)
    change run x 455 (i+54-210)=_ at e
    rw [Five.Guarded.after,shift,frame,show i+ -↑(611:Nat)+↑(455:Nat)=i+54-210 by omega]
    exact e
  intro i hi
  have e := (f i hi).symm
  change run x 455 (0+↑i-210)=_ at e
  rw [Five.Guarded.after,shift,frame,
    show (-54:Int)+↑i+ -↑(611:Nat)+↑(455:Nat)=0+↑i-210 by omega]
  exact e

theorem Impact.below (h : Impact d x y q) (j : Int) (hi : j< -61) :
    x j=Quad.base d y (j+2) := by
  rw [h.1 _ (by omega),fill,if_pos (by omega),show j+54-52=j+2 by omega]

theorem Impact.low (h : Impact d x y q) (j : Int) (hi : j< -61) :
    shield d x j=stock 0 j := by
  rw [Quad.shield]
  split
  · rfl
  rw [h.below j hi,Quad.base.raw _ _ _ (by omega) (by unfold Quad.cells Quad.time;omega)]
  rw [Int.add_sub_cancel]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
