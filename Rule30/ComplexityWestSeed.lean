import Rule30.ComplexityWestLookup
import Rule30.BlankCodeEdge

/-!
Each of the 119 sites either copies a single input bit or is constant.
All sixteen assignments reach the same 401-column clock, with different
phases. Here the finite initialization is checked on packed bits.
-/
namespace Rule30.Complexity.West.Wheel

set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 9000

def mask1 : Nat := 0x480800800840220000010400008213
def maskA : Nat := 0x104881020000003418000000c1468
def maskB : Nat := 0x302000200504944804681808220900
def maskC : Nat := 0x250410f000a002002006300112000
def maskD : Nat := 0x130400221080490000040000000
def phases : Nat := 0x76943ad8fe1cb250

def phase (k : Nat) := (phases >>> (4*k)) % 16

def literal (k : Nat) : Nat :=
  mask1 ||| (if k.testBit 0 then maskA else 0) |||
    (if k.testBit 1 then maskB else 0) |||
    (if k.testBit 2 then maskC else 0) |||
    (if k.testBit 3 then maskD else 0)

def board (k : Fin 16) : Row := fun j =>
  if j<0 then false else (literal k).testBit j.toNat

def stepWord (x : Nat) := ((x <<< 2) ^^^ ((x <<< 1) ||| x)) % (2^401)

def spin (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => stepWord (spin x t)

theorem invert : ∀k : Fin 16, phase (phase k)=k := by decide +kernel

theorem finite : ∀k : Fin 16, literal k < 2^119 := by decide +kernel

def wire (i : Nat) : Fin 6 :=
  if maskA.testBit i then 0 else if maskB.testBit i then 1 else
  if maskC.testBit i then 2 else if maskD.testBit i then 3 else
  if mask1.testBit i then 5 else 4

theorem projection : ∀i : Fin 119, ∀k : Fin 16,
    let j := wire i
    (literal k).testBit i=(if j.val<4 then k.val.testBit j.val else decide (j.val=5)) := by
  decide +kernel

theorem first : archive % (2^32)=2^32-1 := by decide +kernel

def entry (k : Nat) :=
  truth (fun i => (archive % (2^(16*401))).testBit (16*i+phase k)) 401

theorem align : ∀k : Fin 16, spin (literal k) 512=entry k := by decide +kernel

end Rule30.Complexity.West.Wheel
