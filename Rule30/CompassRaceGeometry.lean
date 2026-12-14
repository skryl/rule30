import Rule30.CompassRaceQueue

/-!
A competitor moves west at the exact speed of the left edge. Their
separation preserves the width at that competitor's gate, even after
the pair departs from 01. The midpoint with the other edge preserves
the old gate coordinate. Both measurements use one current row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Center (Edge)
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

def ray (a t : Nat) : Int := -2+2*↑a-↑t

def readWidth (p l : Int) := (p-l).toNat

def readOrigin (p r b : Int) := (p+r+2-b)/2

theorem traveling (a d : Nat) :
    ray a (a+d)=↑a+(-2)-↑d := by
  unfold ray;omega

theorem midpoint (a t : Nat) (b : Int) :
    readOrigin (ray a t) (b+t) b=↑a := by
  unfold readOrigin ray;omega

theorem width (a t w : Nat) :
    readWidth (ray a t) (-↑w-2-↑t)=w+2*a := by
  unfold readWidth ray;omega

theorem kept {x : Row} {a t : Nat} {p : Int} (h : Edge x p) :
    let l := p-↑t
    Edge (run x t) l ∧ ray a t-l=ray a a-(p-↑a) := by
  refine ⟨h.after _,?_⟩
  unfold ray;omega

theorem ringWidth (s a t : Nat) :
    ∃ l r, Edge (run (HeadPilot.live s) t) l ∧
      Beam.Front (run (HeadPilot.live s) t) r ∧
      readWidth (ray a t) l=64*s+2*a ∧ readOrigin (ray a t) r 6=↑a := by
  refine ⟨_,_,(Beam.edge s).after t,Beam.moves (Beam.present s) t,?_,midpoint ..⟩
  unfold readWidth ray;omega

theorem movedGate (p : Program) (j : Nat) (w : Word) (t : Nat) :
    let i := Queue.stop p+↑t
    let y := run (Queue.install p j w) t
    y i=true ∧ ∀ k>i,y k=false := by
  have h := queueGate p j w
  refine ⟨(h t).1,?_⟩
  intro k a
  let d := (k-Queue.stop p).toNat
  have b := (h d).2 t (by unfold d;omega)
  rwa [show Queue.stop p+↑d=k by unfold d;omega] at b

theorem queueWidth (p : Program) (j : Nat) (w : Word) (a t : Nat) :
    let y := run (Queue.install p j w) t
    ∃ l r, Edge y l ∧ y r=true ∧ (∀ k>r,y k=false) ∧
      readWidth (ray a t) l=2*((Queue.panel p).P*Queue.launch j w)+2*a ∧
      readOrigin (ray a t) r (Queue.stop p)=↑a := by
  let q := Queue.panel p
  let z := q.P*Queue.launch j w+1
  have g : Queue.install p j w=frame q.e.seed z := q.fromSeed _
  have f : Edge (Queue.install p j w) (-2*↑z) := by
    rw [g]
    have u := q.e.start.after z
    change Edge (run q.e.seed z) (0-↑z) at u
    constructor
    · rw [frame,show -2*↑z+↑z=0-↑z by omega]
      exact u.1
    intro i hi
    exact u.2 _ (by omega)
  have h := movedGate p j w t
  refine ⟨_,_,f.after t,h.1,h.2,?_,midpoint ..⟩
  unfold readWidth ray z q
  omega

end Rule30.Rotor.Front.Pair.Compass.Race
