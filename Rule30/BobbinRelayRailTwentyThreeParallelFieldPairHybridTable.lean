import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairHybridGate
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairCompile
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Any two-bit update while retaining every pulse of an unbounded count.
All 256 transformations have one footprint and delay.
-/

namespace Field.Pair.Hybrid
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Prime

variable {x y s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace} {p q : Bits}

open Meter

def program : List Gate → Tape → Tape
  | [],s => s
  | g::w,s => stock g (program w s)

theorem sequence (w : List Gate) (p : Bits) :
    Trio.Panel (label p) (label (Pair.enter w p)) (program w) (10734*w.length) (626*w.length) := by
  induction w generalizing p with
  | nil => exact Trio.Logic.idle _
  | cons g w ih =>
    have e := (gate g p).follow (ih (g.update p))
    rw [List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 10734,Nat.add_comm _ 626]
    exact e

def block (f : Table) : Tape → Tape := program (Pair.compile f)

theorem all (f : Table) (p : Bits) :
    Trio.Panel (label p) (label (f p)) (block f) 85872 5008 := by
  have e := sequence (Pair.compile f) p
  rw [Pair.correct,Pair.length] at e
  exact e

variable {w₁ : Tape → Tape}

theorem passThrough (a : Trio.Panel (label p) (label q) w₁ m k) (hn : 2≤n)
    (h : Meter.State x n i p) (d : drop x n=w₁ s) : Meter.State x (n+m) (i+k) q := by
  have t : drop (steps x (12*i)) n=w₁ (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.initial,d,a.shift]
  obtain ⟨g,y⟩ := a.issue hn h.launch t
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,show trace _ _ _=_ from a.through h.initial t,
      Nat.add_comm i k,append_train]
  · rw [Nat.mul_add,steps_add]
    exact y

theorem resume (a : Trio.Panel (label p) (label q) w₁ m k) (hn : 2≤n)
    (h : Meter.State x n i p) (d : drop x n=w₁ (reserve k s)) :
    Meter.State (steps x (12*k)) (n+m) i q ∧ drop (steps x (12*k)) (n+m)=s := by
  have g := passThrough a hn h d
  rw [Nat.add_comm i k] at g
  have v : trace (steps x (12*k)) (n+m) (12*k)=stack k := g.initial.split.1
  exact ⟨g.delay,by rw [Repeat.before,v,a.after d,reserve,Repeat.packed]⟩

def load (f : Table) (s : Tape) := block f (reserve 5008 s)

theorem run (f : Table) (hn : 2≤n) (h : Meter.State x n i p) (d : drop x n=load f s) :
    Meter.State (steps x 60096) (n+85872) i (f p) ∧ drop (steps x 60096) (n+85872)=s :=
  resume (all f p) hn h d

end Field.Pair.Hybrid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
