import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeCover

/-! An arbitrary prefix before a selected literal. All earlier receiver observations are silent. -/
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


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching

open Rearm (West)
open Token

variable {x y : Row} {n k t m d : Nat} {u v : List Token} {b c : Bool}

/-- Reduce the strip of earlier tests one instruction at a time.
    A test still inside this instruction has its own silence certificate. -/
theorem noEarly (h : West x n=wire (u++Token.literal b::v) sky)
    (l : 2≤n) (w : West x n=West y n)
    (f : Arrival x n 23 (6+29*k)) (q : Quiet y n 23)
    (j : n≤m) (a : Line n k t m c u) (o : t<1025+29*(k+periods u)) :
    ¬Match c (frame x t) m := by
  induction u generalizing n k with
  | nil =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le j
    have z := unseen (missing (w.symm.trans h) q t) (Nat.le_add_right _ r) c
    have g : Strip x n 3741 (Tile.dawn b) := (separate (c:=Token.literal b) h).1
    exact withinLeaf l w g f q z a (by rw [periods] at o;omega)
  | cons e u ih =>
    have z := unseen (missing (w.symm.trans h) q t) j c
    rw [List.cons_append,wire] at h
    obtain ⟨g,h'⟩ := separate h
    have v' := (separate (w.symm.trans h)).1
    by_cases p : n+length e≤m
    · rw [periods] at o
      exact ih h' (by omega) (Tile.farther w (by omega)) (g.pass l f)
        (v'.silent q) p a.tail (by omega)
    cases e with
    | panel r s d =>
      rw [length] at p
      exact transfer (panelCover g v' l f q w a j (by omega)) z
    | literal d =>
      rw [length] at p
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le j
      exact previous l w g f q z a (by omega)

theorem literalReady (h : West x n=wire (u++Token.literal b::v) sky)
    (l : 2≤n) (f : Arrival x n 23 (6+29*k)) :
    Tile.Ready (frame x 6) (n+rays u) (k+periods u) b := by
  rw [connected] at h
  have g : Strip x (n+rays u) 3741 (Tile.dawn b) :=
    (separate (c:=Token.literal b) (suffix h)).1
  have a := cross h l f
  exact (awaken g a).opening (by omega) (Rearm.ready a)

theorem marked (g : Tile.Ready (frame x 6) n k b) :
    Match b (frame x (1025+29*k)) (n+1491+b.toNat) := by
  rw [show 1025+29*k=6+(1019+29*k) by omega,Ruler.add]
  cases b
  · exact Tile.Negative.hit g
  exact Tile.Mark.hit g

theorem value (g : Tile.Ready (frame x 6) n k b) :
    frame x (1025+29*k) (-↑(n+1492:Nat))=b := by
  have z := g.output k (Nat.le_refl _)
  rw [←Ruler.add,show 6+(1019+29*k)=1025+29*k by omega] at z
  simpa using z

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
end Rule30.LampStop.Carrier29.Rim
