import Rule30.SuccinctBalanceHalf

/-! Compare with the orbit whose enable bit is off, down to the
input to the third gate. These comparisons track entire western
suffixes, including the history before computed addresses are reached. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
attribute [local irreducible] Rule30.run
set_option maxHeartbeats 5800000

def Rest (y : Row) (n : Nat) (s : RingScan.Tape) := West y n=s ∧ Quiet y n 0

variable {x y : Row} {s z : RingScan.Tape} {v : Plan} {n i j t k d u r : Nat} {b : Bool}

theorem Rest.shift (h : Rest y n s) (l : 2≤n)
    (f : roll 0 s=s) (k : Nat) : Rest (frame y (29*k)) n s := by
  have g := idlePeriod l h.2 (by rw [h.1];exact f) 0 k
  rw [Nat.zero_add,Ruler.origin] at g
  exact ⟨g.trans h.1,later h.2 (by omega)⟩

theorem Rest.next (h : Rest y n s) (l : 2≤n) (g : Crossing s z u t) :
    Rest (frame y t) (n+u) z := g l h.1 h.2

theorem Rest.record (h : Rest y n (feed v i)) (l : 2≤n) (k : Nat) :
    Rest (frame y (21560+29*k)) (n+29332) (feed v (i+1)) := by
  have a := h.next l (path v i 1)
  rw [Nat.mul_one,Nat.mul_one] at a
  rw [Ruler.add]
  exact a.shift (by omega) (fixed _ _) k

theorem singleCross (b : Bool) (s : RingScan.Tape) : Crossing (cell b s) s 7333 5390 := by
  have g : Crossing (cell b s) s (width (direct b true)) (time (direct b true)) :=
    Crossing.install _ _
  rw [(schedule b true).2.1,(schedule b true).2.2.1] at g
  exact @g

theorem hold (p : Tile.Trail x y n t) (q : Tile.Trail (frame x t) (frame y t) n u) :
    Tile.Trail x y n (t+u) := by
  intro r e
  by_cases l : r≤t
  · exact p r l
  have g := q (r-t) (by omega)
  rw [←Ruler.add,←Ruler.add,show t+(r-t)=r by omega] at g
  exact g

theorem together (h : Machine x n k s) (a : Rest y n s)
    (l : n+2*(r-29*k)≤d) : West (frame x r) d=West (frame y r) d :=
  (Tile.startTogether (h.west.trans a.1.symm) h.space h.live.prior a.2).spread l

theorem cutQuiet {p q : List Op} (h : Machine x n 0 (install (p++q) s))
    (a : Rest y n (install (p++q) s)) (g : 1464+ticks p≤r)
    (l : n+2075+rays p+2*(r-(1464+ticks p))≤d) :
    West (frame x r) d=West (frame y r) d := by
  have z := partialRun h
  rw [install,loadAppend] at a
  have f := a.next h.space (Crossing.front _)
  have v := f.next (by omega) (Crossing.ops p _)
  rw [←Ruler.add] at v
  have e : Before (frame x (1464+ticks p)) (n+2075+rays p) 0 0 := by intro _ l;omega
  have j := (Tile.startTogether (z.west.trans v.1.symm) (by omega) e v.2).spread
    (r:=r-(1464+ticks p)) (m:=d) (by omega)
  rw [←Ruler.add,←Ruler.add,Nat.add_sub_of_le g] at j
  exact j

theorem mid (h : Machine x n 0 (cell b s)) (a : Rest y n (cell b s))
    (r : Nat) (l : r≤age b) :
    West (frame x r) (n+8763)=West (frame y r) (n+8763) := by
  have u : age b≤5419 := by cases b <;> decide
  by_cases c : r≤4381
  · exact together h a (by omega)
  have eq : direct b true=lead b true++[.write true,.write true,.charge] := rfl
  rw [cell,eq] at h a
  exact cutQuiet h a (by simp [lead,ticks,Op.base];omega)
    (by simp [lead,ticks,rays,Op.base,Op.span];omega)

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
