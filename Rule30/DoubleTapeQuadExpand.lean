import Rule30.DoubleTapeQuadSupply

/-!
Widen four packet signals into four distinct certified prefixes.
Their western boundaries share the same stock continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def encode (q : State) : Five.State := [0,4,2,1][q.val]!
def commands := [437116,344558,137518,503266,381980,110652,335793,218570,152843,502700,336472,9311,109298,277572,203396,27295,454897,449759,272325]
def length (q : State) := [41,42,37,41][q.val]!
def expanded (q : State) := [341011363018,428881224906,11116881098,230849914058][q.val]!
def supply (d : Nat) (y : Row) := Dense.load commands (fill d y)

private def plans (q : State) : Dense.Steps :=
  [[(10,"33331"),(13,"33331"),(15,"13333"),(17,"13333"),(20,"31333"),(23,"13333"),(25,"13333"),(26,"13333"),(27,"13333"),(30,"13333"),(29,"33313"),(29,"33133"),(31,"13333"),(30,"13333"),(32,"13333"),(33,"13333"),(36,"31333"),(38,"31333"),(41,"31333")],
   [(11,"31333"),(12,"13333"),(14,"33331"),(16,"33313"),(18,"13333"),(20,"33313"),(22,"13333"),(23,"33133"),(24,"31333"),(25,"33331"),(27,"31333"),(29,"13333"),(31,"13333"),(31,"33331"),(33,"13333"),(36,"13333"),(38,"31333"),(39,"13333"),(42,"31333")],
   [(10,"13333"),(10,"13333"),(13,"13333"),(15,"13333"),(18,"33133"),(20,"13333"),(22,"33313"),(24,"13333"),(24,"13333"),(27,"13333"),(30,"13333"),(31,"33313"),(31,"13333"),(31,"13333"),(33,"31333"),(34,"13333"),(35,"31333"),(35,"31333"),(37,"33133")],
   [(11,"13333"),(14,"13333"),(15,"33133"),(17,"13333"),(18,"13333"),(19,"13333"),(21,"13333"),(24,"13333"),(26,"13333"),(25,"13333"),(28,"13333"),(29,"33133"),(32,"33313"),(34,"31333"),(34,"13333"),(34,"13333"),(37,"13333"),(39,"13333"),(41,"33313")]][q.val]!

theorem safe : commands.all Dense.safe=true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem tested (q : State) :
    Three.Cards.check (length q) (expanded q) commands (plans q)
      8 (Five.packet (encode q))=true := by
  decide +revert +kernel

def Impact (d : Nat) (x y : Row) (q : State) :=
  (∀ i< -71, x i=fill d y (i+71)) ∧ Fits x (-71) (length q) (expanded q)

variable {d n : Nat} {q : State} {x y : Row}

theorem supply.pins (d : Nat) (h : Pins x n y) :
    Pins (supply d x) (292+cells d+n) (supply d y) := by
  have a := Dense.pins safe (fill.pins d h)
  rwa [show 292+cells d+n=19*commands.length+(cells d-69+n) by
    rw [show commands.length=19 by rfl];unfold cells;omega]

theorem opening (h : Five.Held x (supply d y) (encode q)) :
    Impact d (Five.Guarded.after x 247 290) y q := by
  obtain ⟨a,f⟩ := Three.Cards.run_all (y:=fill d y) (ps:=plans q)
    safe h.base h.data (tested q)
  constructor
  · intro i hi
    have e := a (i+71) (by omega)
    change run x 247 (i+71-114)=_ at e
    rw [Five.Guarded.after,shift,frame,show i+ -↑(290:Nat)+↑(247:Nat)=i+71-114 by omega]
    exact e
  intro i hi
  have e := (f i hi).symm
  change run x 247 (0+↑i-114)=_ at e
  rw [Five.Guarded.after,shift,frame,
    show (-71:Int)+↑i+ -↑(290:Nat)+↑(247:Nat)=0+↑i-114 by omega]
  exact e

theorem Impact.below (h : Impact d x y q) (j : Int) (hi : j< -71) :
    x j=base d y (j+2) := by
  rw [h.1 _ hi,fill,shift,show j+71+ -69=j+2 by omega]

theorem Impact.low (h : Impact d x y q) (j : Int) (hi : j< -71) :
    shield d x j=stock 0 j := by
  rw [shield]
  split
  · rfl
  rw [h.below j hi,base.raw _ _ _ (by omega) (by unfold cells time;omega)]
  rw [Int.add_sub_cancel]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
