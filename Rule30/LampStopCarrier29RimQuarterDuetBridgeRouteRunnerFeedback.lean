import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerLoop

/-! Counter feedback without an appointment supplied by a
reader. The old count drives the 199-ray bridge. Its actual output
is the initial live state of the next charged instruction list.
The list releases its accumulated charge as another full counter. -/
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
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
open Rearm (Machine West)

namespace Feedback

def cell : Op → RingScan.Tape → RingScan.Tape
  | .write b,s => Logic.apply b s
  | .charge,s => line 1 s

def close (s : RingScan.Tape) :=
  Rearm.prep Pair.Op.release.start 199 (Rearm.carrier 1 144) s

def load : List Op → RingScan.Tape → RingScan.Tape
  | [],s => s
  | d::u,s => cell d (load u s)

variable {x : Row} {s : RingScan.Tape} {n k : Nat} {a : Bool} {u : List Op}

theorem step (d : Op) (f : Live x n k a (cell d s)) :
    Live (frame x d.base) (n+d.span) (k+d.add a) (d.output a) s := by
  have l := f.space
  cases d with
  | write b =>
    have z := Logic.step (b:=b) (s:=s) l f.pulse f.west
    exact ⟨by change 2≤n+763;omega,z.1,z.2⟩
  | charge => exact Live.next (r:=0) f

theorem pass (f : Live x n k a (load u s)) :
    Live (frame x (ticks u)) (n+rays u) (k+cost u a) (eval u a) s := by
  induction u generalizing x n k a with
  | nil =>
    rw [ticks,Ruler.origin]
    exact f
  | cons d u ih =>
    rw [ticks,Ruler.add,rays,cost,←Nat.add_assoc,←Nat.add_assoc,eval]
    exact ih (step d f)

theorem discharge (f : Live x n k a (close s)) :
    Machine (frame x 144) (n+199) k s := by
  have l := f.space
  have h : Pair.Slot x n 0 .release := by
    intro i d
    change West x n i=_
    rw [f.west,close,Rearm.prep,Rec.concat,if_pos (show i<199 from d)]
    rfl
  have z := Pair.release f.pulse l h
  rw [Nat.add_comm (29*k)] at z
  exact Rearm.common (by omega) z (Rearm.farther f.west)

inductive Test
  | any
  | twice
  deriving DecidableEq, Repr

def Test.mode : Test → Bool
  | .any => true
  | .twice => false

def Test.lead : Test → List Rearm.Op
  | .any => []
  | .twice => [.add true]

def Test.take : Test → Nat → Bool
  | .any,k => decide (0<k)
  | .twice,k => decide (1<k)

def Test.value (d : Test) (k : Nat) := Rearm.eval d.lead k

theorem Test.legal (d : Test) (k : Nat) : d.mode=true ∨ 0<d.value k := by
  cases d <;> simp [Test.mode,Test.value,Test.lead,Rearm.eval,Rearm.Op.act]

theorem Test.compare (d : Test) (k : Nat) :
    Sensor.running d.mode (d.value k) 0=d.take k := by
  have h := sum d.mode (d.value k)
  have y : (lowBit d.mode (d.value k)).toNat≤1 := by
    cases lowBit d.mode (d.value k) <;> decide
  cases d <;>
    simp only [Sensor.running,Test.take,decide_eq_decide,Test.mode,Test.value,Test.lead,
      Rearm.eval,Rearm.Op.act,Bool.toNat_true,Bool.toNat_false,halfUp] at h y ⊢ <;> omega

def Test.duration (d : Test) := Rearm.ticks d.lead+moment d.mode 0+148
def Test.width (d : Test) := Rearm.span d.lead+9927

def accept (d : Test) (s : RingScan.Tape) :=
  Rearm.pack d.lead (mount d.mode (Sensor.install false d.mode 0 (receiver s)))

theorem physical (d : Test) (h : Machine x n k (accept d s)) :
    frame x (Rearm.ticks d.lead+moment d.mode 0)
      (-↑(n+Rearm.span d.lead+9727:Nat))=d.take k ∧
    Live (frame x d.duration) (n+d.width) 0 (d.take k) s := by
  have g : Machine (frame x (Rearm.ticks d.lead)) (n+Rearm.span d.lead) (d.value k)
      (mount d.mode (Sensor.install false d.mode 0 (receiver s))) :=
    Rearm.Machine.run d.lead (s:=mount d.mode (Sensor.install false d.mode 0 (receiver s))) h
  obtain ⟨_,u,w⟩ := attached (d:=d.mode) (k:=d.value k)
    (s:=Sensor.install false d.mode 0 (receiver s)) g
  have j := transfer (s:=s) (j:=0) (by omega) u w (by omega) (usable (d.legal k))
  rw [←d.compare]
  constructor
  · rw [Ruler.add]
    exact j.1
  have y := j.2 false
  dsimp only at y
  rw [Bool.xor_false] at y
  rw [Test.duration,Ruler.add,Ruler.add,Test.width,←Nat.add_assoc n]
  exact ⟨by omega,y.1,y.2⟩

structure Block where
  test : Test
  ops : List Op
  deriving DecidableEq, Repr

def Block.install (b : Block) (s : RingScan.Tape) :=
  accept b.test (load b.ops (close s))

def Block.span (b : Block) := b.test.width+rays b.ops+199
def Block.time (b : Block) := b.test.duration+ticks b.ops+144
def Block.result (b : Block) (k : Nat) := cost b.ops (b.test.take k)

theorem update (b : Block) (h : Machine x n k (b.install s)) :
    Machine (frame x b.time) (n+b.span) (b.result k) s := by
  have z := discharge (pass (u:=b.ops) (physical b.test h).2)
  rw [Nat.zero_add,←Ruler.add,←Ruler.add] at z
  rw [Block.time,Block.span,←Nat.add_assoc n,←Nat.add_assoc n]
  exact z

theorem marker (d : Test) (u v : List Op)
    (h : Machine x n k (accept d (load (u++v) (close s)))) :
    let a := d.take k
    let t := d.duration+ticks u+29*cost u a
    frame x t (1-↑(n+d.width+rays u:Nat))=(!eval u a) := by
  have q (s : RingScan.Tape) : load (u++v) s=load u (load v s) := by
    clear h
    induction u with
    | nil => rfl
    | cons b u ih => rw [List.cons_append,load,load,ih]
  rw [q] at h
  have z := (pass (u:=u) (physical d h).2).bit
  rw [Nat.zero_add,←Ruler.add,←Ruler.add,←Nat.add_assoc] at z
  exact z

end Feedback

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
