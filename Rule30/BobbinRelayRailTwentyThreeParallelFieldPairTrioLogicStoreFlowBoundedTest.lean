import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowBoundedClean

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Count-to-control followed by a state-dependent update. Neither operation needs a copy of the incoming counter or control.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Bounded
open Field.Crystal
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)

def receiver (f : Project.Function) (s : Tape) :=
  assemble clean (Project.select f (reserve 26 s))

def load (f : Project.Function) (s : Tape) :=
  Reset.setup (Field.Crystal.plate 62 cell62 prefix56 (receiver f s))

theorem receive (f : Project.Function) (hi : i≤4) (hn : 2≤n)
    (h : Future x n (tail i)) (d : drop x n=receiver f s) :
    Running (steps x 312) (n+478) i (f (code i)) ∧ drop (steps x 312) (n+478)=s := by
  have g := (back hi).follow (Project.write f (code i))
  rw [show 12+i+14=26+i by omega] at g
  have u : Running x (n+478) (26+i) (f (code i)) := by
    obtain ⟨q,m⟩ := g.issue (s:=reserve 26 s) hn ⟨h⟩ d
    exact ⟨q,m⟩
  have t : drop x (n+478)=reserve 26 s := g.after d
  have q : trace (steps x 312) (n+478) 312=stack 26 := u.pulses.split.1
  exact ⟨u.delay,by rw [Repeat.before,q,t,reserve,Repeat.packed]⟩

theorem run (f : Project.Function) (hi : i≤4) (hn : 2≤n)
    (h : Running x n i b) (d : drop x n=load f s) :
    Running (steps x 608) (n+894) i (f (code i)) ∧ drop (steps x 608) (n+894)=s := by
  rw [load] at d
  obtain ⟨p,q⟩ := Reset.convert hn h d
  obtain ⟨e,t⟩ := Piece.clock (front hi) (by omega) p q
  have u := receive f hi (by omega) e t
  rw [←steps_add,←steps_add] at u
  exact u

def isZero (p : Bits) : Bool := !(p.1 || p.2)

theorem matchesZero (hi : i≤4) : isZero (code i)=decide (i=0) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem zero (hi : i≤4) (hn : 2≤n) (h : Running x n i b) (d : drop x n=load isZero s) :
    Running (steps x 608) (n+894) i (decide (i=0)) ∧ drop (steps x 608) (n+894)=s := by
  rw [←matchesZero hi]
  exact run isZero hi hn h d

theorem dispatch (o : Op) (a : Bool) (hi : i≤4) (hn : 2≤n)
    (h : Running x n i b) (d : drop x n=load isZero (o.stock a s))
    (ok : o.allowed i (decide (i=0)) a) :
    Running (steps x 4244) (n+6202) (o.update i (decide (i=0)) a)
      (o.next (decide (i=0),a)) ∧ drop (steps x 4244) (n+6202)=s := by
  obtain ⟨p,q⟩ := zero hi hn h d
  have u := o.step (by omega) p q ok
  rw [←steps_add] at u
  exact u

end Bounded

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
