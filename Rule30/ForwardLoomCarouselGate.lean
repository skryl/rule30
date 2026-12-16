import Rule30.ForwardLoomCarouselSweep

/-! Three rotations expose the operands. The last step consumes the
oldest operand and stores the Rule 110 answer alongside its two
successors. The same continuation works after arbitrary pin edits. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Recurrent (frame frame_add)
open Braid.Scan (rule110)

def pass := sweep ++ turn
def gate := pass ++ (pass ++ (pass ++ solve))
def choose (x : Row) (b c v : Bool) := frame (force x (slot b c) v) 71
def trial (x : Row) (b c u v w : Bool) :=
  frame (choose (choose (choose x b c u) c u v) u v w) 42

variable {x y : Row} {a b c : Bool}

theorem rolled (g : Packet x (load turn y) (bits a b c)) :
    Packet (frame x 71) y (bits b c a) := by
  have e := Held.step g
  rw [turnCost,rotate _ _ _] at e
  exact e

theorem exposed (g : Packet x (load pass y) (bits a b c)) (p : Pair) :
    frame x (when p) 7=a := by
  rw [pass,load.add] at g
  exact observed g p

theorem rotateBit (g : Packet x (load pass y) (bits a b c)) :
    Packet (frame x 575) y (bits b c a) := by
  rw [pass,load.add] at g
  rw [show 575=504+71 by decide,frame_add]
  exact rolled (swept g)

theorem writeBit (g : Packet x (load pass y) (bits a b c)) (v : Bool) :
    Packet (choose x b c v) y (bits b c v) := by
  rw [pass,load.add] at g
  exact rolled (chosen g v)

theorem unchanged (g : Packet x (load pass y) (bits a b c)) :
    choose x b c a=frame x 575 := by
  have u : set (frame x (when (slot b c))) a=frame x (when (slot b c)) := by
    funext j
    rw [set]
    split
    · subst j;exact (exposed g _).symm
    rfl
  have l := (slot b c).isLt
  rw [choose,force,u,←frame_add,←frame_add,
    show when (slot b c)+(504-when (slot b c)+71)=575 by unfold «when»;omega]

theorem solved (g : Packet x (load solve y) (bits a b c)) :
    Packet (frame x 42) y (bits b c (rule110 a b c)) := by
  have e := Held.step g
  rw [solveCost,compute _ _ _] at e
  exact e

theorem result (g : Packet x (load gate y) (bits a b c)) :
    Packet (frame x 1767) y (bits b c (rule110 a b c)) := by
  rw [gate,load.add,load.add,load.add] at g
  rw [show 1767=575+575+575+42 by decide,frame_add,frame_add,frame_add]
  exact solved (rotateBit (rotateBit (rotateBit g)))

theorem allEight (g : Packet x (load gate y) (bits a b c)) (u v w : Bool) :
    Packet (trial x b c u v w) y (bits v w (rule110 u v w)) := by
  rw [gate,load.add,load.add,load.add] at g
  exact solved (writeBit (writeBit (writeBit g u) v) w)

end Rule30.ForwardLoom.Carousel
