import Rule30.BobbinLogicTailBoundaryPulseWatch

/-! A finite countdown program ending in a threshold gate. The
preparation of the instruction half-line, the detector and its date
are independent of the starting count and every computed decision.
Each instruction dynamically chooses its successor's count. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open HiddenTile
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Watch.Program
open Three (western)
open Ruler (frame)
open Register (detector)
open Restart (Past)
open Loop (Machine)

variable {x : Row} {s : Tape} {w h k : Nat} {u : List Loop.Op} {b : Bool}

def code : List Loop.Op → Tape → Tape
  | [],s => s
  | o::v,s => o.slot (code v s)
def elapsed : List Loop.Op → Nat
  | [] => 0
  | o::v => o.cost+elapsed v
def span : List Loop.Op → Nat
  | [] => 0
  | o::v => o.size+span v
def value (h : Nat) : List Loop.Op → Nat
  | [] => h
  | o::v => value (o.act h) v
def legal (h : Nat) : List Loop.Op → Prop
  | [] => True
  | o::v => o.k≤h ∧ legal (o.act h) v

theorem execute (m : Machine x w h (code u s)) (a : legal h u) :
    Machine (frame x (elapsed u)) (w+span u) (value h u) s := by
  induction u generalizing x w h with
  | nil =>
    rw [elapsed,Ruler.origin,span,Nat.add_zero,value]
    exact m
  | cons o u ih =>
    rw [legal] at a
    rw [code] at m
    rw [elapsed,span,value,Ruler.add,←Nat.add_assoc]
    exact ih (m.step a.1) a.2

def ending (k : Nat) (b : Bool) (s : Tape) := delay k (plate b s)
def test (h k : Nat) (b : Bool) := decide (k<h) && b

theorem last (m : Machine x w h (ending k b s)) (l : k≤h) :
    western (frame x (96*k+40)) (w+30)=test h k b ∧
    Sent (frame x (96*k+140)) (w+223) (!test h k b) s := by
  have g : Remain x w (k+(h-k)) := by rw [Nat.add_sub_of_le l];exact m.live
  have q := g.advance.input
  rw [show decide (0<h-k)=decide (k<h) by simp;omega] at q
  have d := Loop.watch g m.space
  rw [m.payload,ending,delay,Repeat.packed] at d
  rw [Ruler.add,Ruler.add]
  have v := deliver m.space q d
  exact ⟨v.1,v.2.1⟩

def time (u : List Loop.Op) (k : Nat) := elapsed u+(96*k+140)
def ray (u : List Loop.Op) := 36+span u+223
def tape (u : List Loop.Op) (k : Nat) (b : Bool) :=
  code u (ending k b (load true (time u k) (ray u)))
def initial (h : Nat) (u : List Loop.Op) (k : Nat) (b : Bool) :=
  Loop.install h (tape u k b)
def start (u : List Loop.Op) (k : Nat) := offset (time u k+42) (ray u+60)
def board (h : Nat) (u : List Loop.Op) (k : Nat) (b : Bool) :=
  placed (initial h u k b) (time u k+42) (ray u+60)
def output (h : Nat) (u : List Loop.Op) (k : Nat) (b : Bool) :=
  test (value h u) k b
def when (u : List Loop.Op) (k : Nat) := date (time u k+42) (ray u+60)

theorem common (h : Nat) (u : List Loop.Op) (k : Nat) (b : Bool) (i : Nat) :
    board h u k b (-↑(36+i:Nat)-start u k)=tape u k b i := by
  have v := congrFun (Loop.ready h (tape u k b)).payload i
  rw [board,placed,Fir.view,start,
    show offset (time u k+42) (ray u+60)+(-↑(36+i:Nat)-offset (time u k+42) (ray u+60))=
      -↑(36+i:Nat) by omega]
  exact v

theorem east (h : Nat) (u : List Loop.Op) (k : Nat) (b : Bool) (i : Int)
    (l : ↑(Loop.shift h)-start u k<i) : board h u k b i=Three.wind 4 i := by
  have g : start u k%20=0 := aligned _ _
  have e : start u k≤0 := by
    unfold start offset port Turn.origin Turn.port Buffer.center size
    omega
  change Loop.install h (tape u k b) (start u k+i)=_
  rw [Loop.east _ _ _ (by omega),Three.wind,Three.wind,Three.phaseBit,Three.phaseBit,
    show (start u k+i-1).toNat%20=(i-1).toNat%20 by omega]

theorem ready (a : legal h u) (l : k≤value h u) (b : Bool) :
    western (frame (initial h u k b) (elapsed u+(96*k+40))) (36+span u+30)=output h u k b ∧
    Sent (frame (initial h u k b) (time u k)) (ray u) (!output h u k b)
      (load true (time u k) (ray u)) := by
  have m := execute (s:=ending k b (load true (time u k) (ray u)))
    (Loop.ready h (tape u k b)) a
  rw [time,Ruler.add _ (elapsed u),Ruler.add _ (elapsed u)]
  exact last m l

theorem result (a : legal h u) (l : k≤value h u) (b : Bool) :
    Past (board h u k b) (bound (time u k+42) (ray u+60)) ∧
    ∀t,detector.fires (Rule30.run (board h u k b) t) ↔
      t=when u k ∧ output h u k b=true := by
  obtain ⟨v,d⟩ := report (by unfold ray;omega) (ready a l b).2
  refine ⟨v,fun t => ?_⟩
  have g := d t
  rw [show ((!output h u k b) ^^ true)=output h u k b by cases output h u k b <;> rfl] at g
  exact g

theorem eventually (a : legal h u) (l : k≤value h u) (b : Bool) :
    detector.eventually (board h u k b) ↔ output h u k b=true := by
  constructor
  · rintro ⟨t,g⟩
    exact (((result a l b).2 t).mp g).2
  intro z
  exact ⟨_,((result a l b).2 _).mpr ⟨rfl,z⟩⟩

end Watch.Program

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
