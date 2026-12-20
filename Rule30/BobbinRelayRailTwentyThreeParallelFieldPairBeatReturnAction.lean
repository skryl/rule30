import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturnTwin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The incoming marker controls a full-adder carry. Its value changes the timer duration, hence the three-input XOR at a common visit. The resulting cell becomes the next marker 171 ticks later on the same orbit.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

namespace Return
open Link

variable {x s : Tape} {n i j k : Nat} {a b c z : Bool}

structure Action where
  more : Nat
  u : Bool
  v : Bool
  b : Bool
  c : Bool

namespace Action

variable {h : Bool}

def m (a : Action) := a.more+1
def date (a : Action) := test a.m
def clock (a : Action) := 96*(a.date+2)
def rays (a : Action) := width (route a.m a.u a.v)+290
def cut (a : Action) (n : Nat) := n+width (route a.m a.u a.v)
def bit (a : Action) (h : Bool) := Parallel.carry h a.u a.v
def length (a : Action) (h : Bool) := duration a.m (a.bit h)
def next (a : Action) (h : Bool) := active (!(a.bit h)) a.b a.c
def stock (a : Action) (s : Tape) :=
  prefixTape (route a.m a.u a.v) (load a.date a.b a.c (extra s))

theorem shape (a : Action) : a.rays=1722+1216*a.m ∧ a.clock=1152+768*a.m := by
  have e := size a.m a.u a.v
  unfold port at e
  unfold rays clock date test
  omega

theorem ready (a : Action) (hn : 2≤n) (h₀ : Running x n 0 h) (d : drop x n=a.stock s) :
    Running x (a.cut n) (8*a.length h) false ∧
    drop x (a.cut n)=load a.date a.b a.c (extra s) := by
  have e := elapsed (Port.transfer a.m h a.u a.v) hn h₀ d
  rw [Nat.zero_add] at e
  exact ⟨e,endStock d⟩

theorem high (a : Action) (h : Bool) : decide (a.date<a.length h)=(!(a.bit h)) :=
  Port.active a.m _ (by unfold m;omega)

theorem due (a : Action) (h : Bool) : a.date≤a.length h := by
  unfold date length duration
  omega

theorem step (a : Action) (hn : 2≤n) (h₀ : Running x n 0 h) (d : drop x n=a.stock s) :
    let y := steps x a.clock
    steps x (96*a.date+18) (a.cut n+20)=(!(a.bit h)) ∧
    steps x (96*a.date+21) (a.cut n+23)=a.next h ∧
    Running y (n+a.rays) 0 (a.next h) ∧ drop y (n+a.rays)=s ∧
    (a.date+2≤a.length h → State y (a.cut n) (a.length h-(a.date+2)) a.b true a.c) := by
  obtain ⟨r,e⟩ := a.ready hn h₀ d
  have l : 2≤a.cut n := by unfold cut;omega
  have u := ((status r e).gate l (a.due h)).1
  have p := (together l r e (a.due h)).2
  rw [a.high] at p u
  rw [rays,←Nat.add_assoc]
  exact ⟨u,p⟩

theorem assign (a : Action) (hn : 2≤n) (h₀ : Running x n 0 h) (d : drop x n=a.stock s)
    (z : Bool) :
    let y := steps (RingScan.replace (steps x (96*a.date+21)) (a.cut n+23) z) 171
    Running y (n+a.rays) 0 z ∧ drop y (n+a.rays)=s := by
  obtain ⟨r,e⟩ := a.ready hn h₀ d
  rw [rays,←Nat.add_assoc]
  exact assigned (by unfold cut;omega) r e (a.due h) z

end Action

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
