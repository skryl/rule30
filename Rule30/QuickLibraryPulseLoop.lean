import Rule30.QuickLibraryPulseTrace

/-!
A stationary control register. The probe reads memory at tick 12.
It writes the controlled value at tick 26, flips it at 39, then
restores the value at 52. A new instruction may start immediately.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop
open Packet Plan.Packed
open Watched.Control (Pair)

inductive Cmd where
  | probe
  | hold
  | set (b : Bool)
  deriving DecidableEq, Repr

def Cmd.code : Cmd → Nat
  | .probe => 0xc6cdadd65dff4
  | .hold => 0x9e31ea976760e
  | .set false => 0x9e31ea879091c
  | .set true => 0x9e31ea879088c

def Cmd.out (c : Cmd) (b d : Bool) : Bool :=
  match c with
  | .probe => !b && d
  | .hold => b
  | .set v => v

def Cmd.input (c : Cmd) (w : Nat) := join 1 52 c.code w
def Cmd.next (c : Cmd) (w : Nat) := evolve (c.input w) 52
def sense (w : Nat) := (evolve (Cmd.probe.input w) 12).testBit 50

def len (b : Bool) := if b then 9 else 10
def tag (b : Bool) := if b then 0x155 else 0x2a1
def Reg (b : Bool) (w : Nat) := w%2^(len b)=tag b

def Cmd.front (c : Cmd) (i : Nat) := evolve (c.input 0x155) i % 4
def Cmd.pair (c : Cmd) (i : Nat) : Pair :=
  ((c.front i).testBit 0,(c.front i).testBit 1)

def Cmd.guess (c : Cmd) (b : Bool) : List Nat :=
  (List.range 32).map (fun j => c.input (tag b + j*2^(len b)))

def Cmd.pick (c : Cmd) (d : Bool) (t z : Nat) : Bool :=
  if c=.probe ∧ t=12 then z.testBit 50 == d else true

def Primed (w : Nat) := w%4096=0x355 ∨ w%4096=0x555 ∨ w%4096=0xd55

def Cmd.check (c : Cmd) (b d : Bool) (t z : Nat) : Bool :=
  let v := c.out b d
  if t=52 then
    z%2^(len v)==tag v &&
      if c=.probe ∧ v=true then z%4096==0x355 || z%4096==0x555 || z%4096==0xd55 else true
  else
    z%4==c.front t &&
      if c=.probe ∧ t=26 then z.testBit 28 == v
      else if c=.probe ∧ t=39 then z.testBit 15 == !v
      else true

def span (b : Bool) := 52+len b+5
def Cmd.certify (c : Cmd) (b d : Bool) :=
  Trace.accepts (c.pick d) (c.check b d) 0 (span b) (c.guess b) 52

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem probe_false_false : Cmd.probe.certify false false=true := by decide +kernel

private theorem probe_false_true : Cmd.probe.certify false true=true := by decide +kernel

private theorem probe_true_false : Cmd.probe.certify true false=true := by decide +kernel

private theorem probe_true_true : Cmd.probe.certify true true=true := by decide +kernel

private theorem hold_false_false : Cmd.hold.certify false false=true := by decide +kernel

private theorem hold_true_false : Cmd.hold.certify true false=true := by decide +kernel

private theorem set0_false_false : (Cmd.set false).certify false false=true := by decide +kernel

private theorem set0_true_false : (Cmd.set false).certify true false=true := by decide +kernel

private theorem set1_false_false : (Cmd.set true).certify false false=true := by decide +kernel

private theorem set1_true_false : (Cmd.set true).certify true false=true := by decide +kernel

theorem verified (c : Cmd) (b d : Bool) : c.certify b d=true := by
  cases c with
  | probe =>
    cases b <;> cases d
    · exact probe_false_false
    · exact probe_false_true
    · exact probe_true_false
    · exact probe_true_true
  | hold =>
    cases b
    · exact hold_false_false
    · exact hold_true_false
  | set v =>
    cases v <;> cases b
    · exact set0_false_false
    · exact set0_true_false
    · exact set1_false_false
    · exact set1_true_false

end Rule30.Quick.Seven.Library.Pulse.Loop
