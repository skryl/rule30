import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairHybridTable

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One of 81 signed count changes and one of 256 simultaneous updates of
two physical control bits, all at fixed latency. A negative step requires
a positive count. The raw zero strobe does not select the instruction.
-/

namespace Field.Pair.Hybrid
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Prime

variable {x y s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace} {p q : Bits}

structure Op where
  delta : Bits → Fin 3
  change : Table

namespace Op

def key (a : Op) : Meter.Key := ⟨false,a.delta⟩
def ready (a : Op) (p : Bits) (i : Nat) := a.key.ok p i
def count (a : Op) (p : Bits) (i : Nat) := a.key.update p i
def undo (a : Op) (q : Bits) := a.change (Meter.spin true q)
def emit (a : Op) (s : Tape) := prefixTape a.key.word (block a.undo s)
def pack (a : Op) (s : Tape) := a.key.load (load a.undo s)

theorem restore (a : Op) (p : Bits) : a.undo (a.key.move p)=a.change p := by
  obtain ⟨b,c⟩ := p
  cases b <;> cases c <;> rfl

theorem step (a : Op) (hn : 2≤n) (h : Meter.State x n i p) (d : drop x n=a.pack s)
    (l : a.ready p i) :
    Meter.probe x n=decide (i=0) ∧
    Meter.State (steps x 61308) (n+87726) (a.count p i) (a.change p) ∧
    drop (steps x 61308) (n+87726)=s := by
  obtain ⟨z,r,e⟩ := a.key.tick hn h d l
  have k := run a.undo (by omega) r e
  rw [←steps_add,Nat.add_assoc,restore] at k
  exact ⟨z,k⟩

theorem panel (a : Op) (p : Bits) :
    Trio.Panel (label p) (label (a.change p)) a.emit 87726 (5108+(a.delta p).val) := by
  have e := (meter a.key p).follow (all a.undo (a.key.move p))
  rw [restore,Meter.Key.gain,
    show 100+(a.key.select p).val+5008=5108+(a.delta p).val by unfold key;dsimp;omega] at e
  exact e

theorem raw (a : Op) (hn : 2≤n) (h : Meter.State x n i p) (d : drop x n=a.emit s) :
    Meter.State x (n+87726) (i+(5108+(a.delta p).val)) (a.change p) ∧
    drop x (n+87726)=s :=
  ⟨passThrough (a.panel p) hn h d,(a.panel p).after d⟩

theorem stable (a : Op) (h : Stable s) : Stable (a.emit s) := by
  have q := (a.panel (false,false)).shift s 1
  rw [stack,Field.cycle h] at q
  have e := Repeat.unpacked (stack 1) (a.emit s)
  rw [stack,q] at e
  exact e

theorem install (a : Op) (h : Stable s) : a.pack s=a.emit s := by
  have g := Repeat.unpacked (stack 5008) s
  rw [stack,Field.cycle h] at g
  have v := (all a.undo (false,false)).shift s 101
  rw [stack,Field.cycle h] at v
  have t := Repeat.unpacked (stack 101) (block a.undo s)
  rw [stack,v] at t
  rw [pack,Meter.Key.load,load,show reserve 5008 s=s from g,
    show reserve 101 (block a.undo s)=block a.undo s from t]
  rfl

end Op

end Field.Pair.Hybrid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
