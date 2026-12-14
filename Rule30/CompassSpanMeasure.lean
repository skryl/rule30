import Rule30.CompassSpanScale

/-!
In the moving coordinates common to both layouts, the width is the
distance from the leftmost one to ray −2. A known finite bound on
the left support suffices. No tests at other times are involved.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Span
open Center (Edge)
open CTS (Program)
open Pulse (Word)

def width (x : Row) (B : Nat) :=
  B-Odometer.first (fun i => x (↑i-B)) B-2

def covers (x : Row) (B : Nat) := ∀ i< -(↑B : Int), x i=false

theorem measure {x : Row} {B w : Nat} (c : covers x B)
    (h : Edge x (-↑w-2)) : width x B=w := by
  have z : w+2≤B := by
    apply Classical.byContradiction
    intro p
    have a := c (-↑w-2) (by omega)
    rw [h.1] at a;contradiction
  have e : Odometer.first (fun i => x (↑i-B)) B=B-w-2 := by
    apply Tally.found (by omega)
    · dsimp only
      rw [show (↑(B-w-2:Nat):Int)-B= -↑w-2 by omega]
      exact h.1
    intro i hi
    exact h.2 _ (by omega)
  rw [width,e]
  omega

theorem widened {x : Row} {B : Nat} (c : covers x B) (t : Nat) :
    covers (Ruler.frame x t) (B+2*t) := by
  intro i l
  have a := Pulse.hold (x:=x) (t:=t) (j:=i) (by intros;apply c;omega)
  exact a.trans (c _ (by omega))

theorem binaryEdge (p : Program) (j : Nat) (w : Word) :
    Edge (Queue.install p j w) (-↑(2*((Queue.panel p).P*Queue.launch j w):Nat)-2) := by
  unfold Queue.install Queue.Panel.deck
  rw [(Queue.panel p).fromSeed]
  let t := (Queue.panel p).P*Queue.launch j w+1
  have a : Edge (run (Queue.panel p).e.seed t) (0-↑t) :=
    (Queue.panel p).e.start.after t
  constructor
  · rw [Ruler.frame,show -↑(2*((Queue.panel p).P*Queue.launch j w):Nat)-2+
        ↑((Queue.panel p).P*Queue.launch j w+1:Nat)=0-(↑t:Int) by unfold t;omega]
    exact a.1
  intro i g
  exact a.2 _ (by unfold t;omega)

theorem hexEdge (j : Nat) (w : Word) :
    Edge (Ring.row j w) (-↑(64*Ring.launch j w:Nat)-2) := by
  rw [show -(↑(64*Ring.launch j w:Nat):Int)-2= -2*↑(32*Ring.launch j w+1:Nat) by omega]
  exact Beam.edge _

theorem binaryWidth {p : Program} {j B : Nat} {w : Word}
    (h : covers (Queue.install p j w) B) :
    width (Queue.install p j w) B=2*((Queue.panel p).P*Queue.launch j w) :=
  measure h (binaryEdge p j w)

theorem hexWidth {j B : Nat} {w : Word} (h : covers (Ring.row j w) B) :
    width (Ring.row j w) B=64*Ring.launch j w :=
  measure h (hexEdge j w)

theorem queueStart (p : Program) (w : Word) :
    covers ((Queue.code p).row w) (2*Queue.stamp p w) := by
  rw [Queue.encoded]
  exact fun _ h => Queue.outside p w _ (.inl (by unfold Queue.start;omega))

theorem ringStart (w : Word) :
    covers (Ring.code.row w) (2*(32*Ring.launch 0 w+1)) := by
  rw [Ring.encoded]
  exact fun _ h => (Beam.edge (Ring.launch 0 w)).2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Span
