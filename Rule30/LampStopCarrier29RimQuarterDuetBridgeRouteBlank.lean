import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteBoard

/-! A common 12-site prefix at every quiet phase.
The two receiver words are excluded inside each slot and across
every joint without testing all possible adjacent slot pairs. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route


def edge (p : Nat) := (Pair.Op.release.word p)%2^12

def patch (u m p : Nat) :=
  (((u%2^m) ||| (edge p <<< m)) <<< (3741-m))

structure Guard (u m p q : Nat) : Prop where
  width : 12≤m ∧ m≤3741
  initial : u%2^12=edge p
  yes : Tile.Mark.clear (patch u m q)
  no : Tile.Negative.clear (patch u m q)

structure Blank (x : Row) (n p : Nat) : Prop where
  head : Strip x n 12 (edge p)
  yes : ∀j≥n,¬Tile.Mark.present x j
  no : ∀j≥n,¬Tile.Negative.present x j

variable {x : Row} {n p q u m j i : Nat}

theorem Guard.get (g : Guard u m p q) (h : Strip x n m u) (b : Blank x (n+m) q)
    (e : j<m) (l : i<13) :
    (patch u m q).testBit (i+(3741-m+j))=x (-↑(n+j+i:Nat)) := by
  have d := g.width
  rw [patch,Nat.testBit_shiftLeft,decide_eq_true (by omega : 3741-m≤i+(3741-m+j)),
    Bool.true_and,show i+(3741-m+j)-(3741-m)=i+j by omega,
    Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  by_cases r : i+j<m
  · simp only [decide_eq_true r,Bool.true_and,decide_eq_false (by omega : ¬m≤i+j),
        Bool.false_and,Bool.or_false]
    rw [show n+j+i=n+(i+j) by omega]
    exact (h _ r).symm
  simp only [decide_eq_false r,Bool.false_and,decide_eq_true (by omega : m≤i+j),
    Bool.true_and,Bool.false_or]
  rw [show n+j+i=n+m+(i+j-m) by omega]
  exact (b.head _ (by omega)).symm

theorem Blank.add (g : Guard u m p q) (h : Strip x n m u) (b : Blank x (n+m) q) :
    Blank x n p := by
  have d := g.width
  refine ⟨(h.take (z:=12) (by omega)).residue g.initial,?_,?_⟩
  · intro r l
    by_cases f : n+m≤r
    · exact b.yes _ f
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    intro w
    apply Tile.Mark.miss g.yes (show 3741-m+j<3741 by omega)
    intro i y
    exact (g.get h b (by omega) (by omega)).trans (w _ y)
  intro r l
  by_cases f : n+m≤r
  · exact b.no _ f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  intro w
  apply Tile.Negative.miss g.no (show 3741-m+j<3741 by omega)
  intro i y
  exact (g.get h b (by omega) y).trans (w _ y)

theorem edge_time (e : p%29=q%29) : edge p=edge q := by
  rw [edge,edge,Pair.Op.word,Pair.Op.word,e]

theorem Blank.period (b : Blank x n p) (e : p%29=q%29) : Blank x n q := by
  refine ⟨?_,b.yes,b.no⟩
  rw [←edge_time e]
  exact b.head

theorem Guard.period {s t : Nat} (g : Guard u m p q) (e : p%29=s%29) (d : q%29=t%29) :
    Guard u m s t := by
  refine ⟨g.width,g.initial.trans (edge_time e),?_,?_⟩
  · rw [patch,←edge_time d]
    exact g.yes
  rw [patch,←edge_time d]
  exact g.no

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
