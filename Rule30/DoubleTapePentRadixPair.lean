import Rule30.DoubleTapePentRadixCommandsSlot
import Rule30.HiddenTileHollyTallyPin

/-! Two independent data bits and two freshly generated admissions.
The packet holds a, b, c. The first input u gives A = a xor b xor u.
The second input v gives B = c xor v. The packet returns c, A, B. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair
open Hub (first second third shift)
open Seven (rotate)
open Three (output)
open Toggle (routeIn)

abbrev Data := Bool × Bool

def bits (a b c : Bool) := Three.word 0 a b c
def parity (i : Value) := first i ^^ second i
def left (i : Value) (u : Bool) := parity i ^^ u
def right (i : Value) (v : Bool) := third i ^^ v
def store (i : Value) (a b : Bool) := bits (third i) a b
def advance (d : Data) (i : Value) := store i (left i d.1) (right i d.2)
def source (a b : Bool) : Value := [0,6,3,7][2*a.toNat+b.toNat]!
def pickA (i : Value) := source (parity i) (third i)
def pickB (i : Value) (a : Bool) := source (third i) a
def giveA (i : Value) (u : Bool) := bits (left i u) (third i) (parity i)
def giveB (i : Value) (a v : Bool) := bits (right i v) (third i) a
def hold (i : Value) (a : Bool) := bits (third i) (parity i) a

def beforeA := decode 80 0x1b0e72c08e02b29acb26f64
def afterA := decode 81 0x32b286049a66a94296c7
def beforeB := decode 80 0x88f924eeceeda82c18c01605
def afterB := decode 81 0x19aeb6ecc6cc8fcb14f449980

set_option maxRecDepth 8000
set_option maxHeartbeats 30000000

theorem digits (a b c : Bool) :
    first (bits a b c)=a ∧ second (bits a b c)=b ∧ third (bits a b c)=c :=
  Three.word_digits 0 a b c

theorem roundTrip (i : Value) : bits (first i) (second i) (third i)=i := by
  decide +revert +kernel

theorem firstTaken (i : Value) (u a : Bool) : shift (giveA i u) a=hold i a := by
  decide +revert +kernel

theorem secondTaken (i : Value) (a v b : Bool) : shift (giveB i a v) b=store i a b := by
  decide +revert +kernel

theorem lengths : cost beforeA=80 ∧ cost afterA=81 ∧ cost beforeB=80 ∧ cost afterB=81 :=
  by decide +kernel

theorem inA (i : Value) :
    apply beforeA (Opcode.dest (rotate (rotate i)))=entry (pickA i) := by
  decide +revert +kernel

theorem outA (i : Value) (u : Bool) :
    apply afterA (entry (Tally.target (pickA i) u))=entry (routeIn first (giveA i u)) := by
  decide +revert +kernel

theorem inB (i : Value) (a : Bool) :
    apply beforeB (output (hold i a))=entry (pickB i a) := by
  decide +revert +kernel

theorem outB (i : Value) (a v : Bool) :
    apply afterB (entry (Tally.target (pickB i a) v))=entry (routeIn first (giveB i a v)) := by
  decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Radix.Pair
