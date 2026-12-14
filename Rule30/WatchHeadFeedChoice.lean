import Rule30.WatchHeadFeedTail

/-!
The full comparison chooses a stream of addresses on the same orbit
as the four amounts. This file allows any instruction stream. The
finite input family below uses a common periodic continuation.
-/
namespace Rule30.HeadFeed
open Ruler (frame add)
open HeadScale (Input)
open HeadCascade (nor)
open Quad.Glider
open Quad.Glider.Choice (Stream Machine Pair program state count stamp drop site clock bus)

def track (c : Input) (s : Stream) : Row := fun i => Choice.road s 0 (i-outlet c)
def engine (c : Input) (s : Stream) := seed c (track c s)
def initial (c : Input) (w : List Pair) := engine c (program w)

variable {x : Row} {j : Int} {q : Bool} {c : Input} {s : Stream}

theorem enter (h : Outlet x (outlet c) q (track c s)) :
    Machine x (outlet c) q s :=
  ⟨h.port,Choice.Tape.of_road h.below⟩

variable (c : Input) (s : Stream)

theorem machine (order : c.low≤c.high) :
    Machine (frame (engine c s) (arrival c)) (outlet c) (vote c.k c.equal) s :=
  enter (drive c _ order)

theorem decision (order : c.low≤c.high) (arm : c.k=true) :
    Machine (frame (engine c s) (arrival c)) (outlet c) c.equal s := by
  have f := machine c s order
  rwa [arm,show vote true c.equal=c.equal from rfl] at f

theorem changed (arm : c.k=true) (eq : c.high=c.low) (a b : Bool) :
    Machine (frame (altered c (track c s) a b) 2485) (outlet c) (nor a b) s :=
  enter (reroute c _ a b arm eq)

theorem diverted (order : c.low≤c.high) (arm : c.k=true) (b : Bool) :
    Machine (frame (switch c (track c s) b) 2485) (outlet c) b s :=
  enter (divert c _ order arm b)

theorem progress (order : c.low≤c.high) (arm : c.k=true) (i : Nat) :
    Machine (frame (engine c s) (arrival c+stamp s c.equal i)) (site (outlet c) i)
      (state s c.equal i) (drop s i) := by
  rw [add]
  exact ((decision c s order arm).run i).2

theorem visit (order : c.low≤c.high) (arm : c.k=true) (i m : Nat)
    (le : m≤count s c.equal i) :
    Choice.Probe (frame (engine c s) (arrival c+(clock i+46*m))) (bus (outlet c) i)
      (state s c.equal (i+1)) (m==count s c.equal i) := by
  rw [add]
  exact (decision c s order arm).visit _ _ le

theorem operate (order : c.low≤c.high) (arm : c.k=true) (i : Nat) :
    let u := arrival c+(stamp s c.equal i+2114)
    let k := bus (outlet c) i
    let p := state s c.equal (i+1)
    let z := frame (engine c s) u
    z (k+5)=p ∧ z (k-65)=true ∧ z (k-18)=false ∧ z (k-2748)=true ∧
    frame z 2114 (k-2748)=(!p) ∧
    frame (engine c s) (u+4974+46*(!p).toNat) (k-6508)=p := by
  have h := (decision c s order arm).read i
  have w := h.write
  have a := h.advance.2.port.bit
  dsimp only at w a ⊢
  rw [show Table.pick true false (state s c.equal (i+1))=(!state s c.equal (i+1)) by
    cases state s c.equal (i+1) <;> rfl] at w a
  rw [Bool.not_not,show bus (outlet c) i-6513+5=bus (outlet c) i-6508 by omega] at a
  rw [Nat.add_assoc (arrival c+_) 4974,add _ (arrival c+_),add _ (arrival c)]
  exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2,a⟩

end Rule30.HeadFeed
