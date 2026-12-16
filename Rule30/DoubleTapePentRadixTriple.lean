import Rule30.DoubleTapePentRadixPairPin

/-! Three successive writes. The third stage implements any Boolean
function of the two actual preceding admissions, followed by an
optional complement. Its result returns in the same packet. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple
open Hub (first second third shift)
open Pair (bits digits)
open Toggle (routeIn)
open Seven (rotate)
open Three (output)

abbrev Gate := Fin 16

structure Op where
  mix : Bool
  gate : Gate
  u : Bool := false
  v : Bool := false
  w : Bool := false

def index (a b : Bool) := 2*a.toNat+b.toNat
def eval (g : Gate) (a b : Bool) := g.val.testBit (index a b)
def parity (m : Bool) (i : Value) := (m && first i) ^^ second i
def emitA (m : Bool) (i : Value) (u : Bool) := parity m i ^^ u
def emitB (i : Value) (v : Bool) := third i ^^ v
def emitC (g : Gate) (a b w : Bool) := eval g a b ^^ w
def result (o : Op) (a b : Bool) := bits a b (emitC o.gate a b o.w)
def advance (o : Op) (i : Value) := result o (emitA o.mix i o.u) (emitB i o.v)

def giveA (m : Bool) (i : Value) (u : Bool) := bits (emitA m i u) (third i) (parity m i)
def holdA (m : Bool) (i : Value) (a : Bool) := bits (third i) (parity m i) a
def giveB (i : Value) (a v : Bool) := bits (emitB i v) (third i) a
def holdB (i : Value) (a b : Bool) := bits (third i) a b
def giveC (g : Gate) (a b w : Bool) := bits (emitC g a b w) a b
def pickA (m : Bool) (i : Value) : Value := [2,4,1,5][index (parity m i) (third i)]!
def pickB (i : Value) (a : Bool) : Value := [7,0,3,6][index (third i) a]!
def pickC (g : Gate) (a b : Bool) : Value :=
  [[6,7,3,0],[5,4,1,2],[6,7,0,3],[0,7,6,3],
   [0,3,6,7],[5,4,1,2],[1,4,2,5],[0,7,6,3],
   [3,7,0,6],[6,0,7,3],[2,1,4,5],[3,6,0,7],
   [7,0,3,6],[0,7,3,6],[2,1,4,5],[6,0,3,7]][g.val]![index a b]!

def front := decode 58 0x48a8e8dd0b7a8f
def linkCode := decode 54 0x88a3c04efc124
def beforeA (m : Bool) := decode 55 (if m then 0x3e6b8a463de4 else 0x231c84c5941f2)
def afterA := decode 61 0xb1d37d4f0c75ef
def beforeB := decode 53 0xd9dd274208a
def afterB := decode 61 0x1fa2a1d7c6faa4259
def beforeC (g : Gate) := decode 53 [
  0xc43ba7e2b2e,0xf7e2351c43,0x78dc970a405,0x1578c1507cb,
  0x2869edf566,0xf7e2351c43,0x72cfe16d69e,0x1578c1507cb,
  0x77c1fa672dc4,0x6cf82242cfcc,0x1177cba56b7,0x78ace3e7a6b,
  0x71477a987522,0x158e8a27863,0x1177cba56b7,0x6d1ca9e87c16][g.val]!
def afterC (g : Gate) := decode 61 [
  0x1fa2a1dbc0714f387,0x6406f6a2e767f1f,0x3844291f4fc1e12d,0x38436b8147136dab,
  0x384450e37b7e0c43,0x1fa519d1a09136117,0x38420a4ee5cc2f27,0xb1d3fbf28a0dc3,
  0x3842031e73a1fe0b,0x1fa679c69c2fb676d,0xb1d37d4f0c75ef,0xb1d442d58b2d93,
  0x1fa2a1d7c6faa4259,0xb1d442c1c67395,0x3841f502a03a5627,0x384429114276895b][g.val]!

set_option maxRecDepth 8000
set_option maxHeartbeats 60000000

theorem shifted (a b c d : Bool) : shift (bits a b c) d=bits b c d :=
  by decide +revert +kernel

theorem start_cost : cost front=58 := by decide +kernel
theorem link_cost : cost linkCode=54 := by decide +kernel
theorem preA (m : Bool) : cost (beforeA m)=55 := by decide +revert +kernel
theorem postA : cost afterA=61 := by decide +kernel
theorem preB : cost beforeB=53 := by decide +kernel
theorem postB : cost afterB=61 := by decide +kernel
theorem preC (g : Gate) : cost (beforeC g)=53 := by decide +revert +kernel
theorem postC (g : Gate) : cost (afterC g)=61 := by decide +revert +kernel

theorem start_act (i : Value) : apply front (entering i)=Opcode.source i := by decide +revert +kernel
theorem link_act (i : Value) :
    apply linkCode (Opcode.dest i)=Opcode.source (rotate i) := by decide +revert +kernel
theorem inA (m : Bool) (i : Value) :
    apply (beforeA m) (Opcode.dest (rotate (rotate i)))=entry (pickA m i) := by
  decide +revert +kernel
theorem outA (m : Bool) (i : Value) (u : Bool) :
    apply afterA (entry (Tally.target (pickA m i) u))=entry (routeIn first (giveA m i u)) := by
  decide +revert +kernel
theorem inB (m : Bool) (i : Value) (a : Bool) :
    apply beforeB (output (holdA m i a))=entry (pickB i a) := by decide +revert +kernel
theorem outB (i : Value) (a v : Bool) :
    apply afterB (entry (Tally.target (pickB i a) v))=entry (routeIn first (giveB i a v)) := by
  decide +revert +kernel
theorem inC (g : Gate) (i : Value) (a b : Bool) :
    apply (beforeC g) (output (holdB i a b))=entry (pickC g a b) := by decide +revert +kernel
theorem outC (g : Gate) (a b w : Bool) :
    apply (afterC g) (entry (Tally.target (pickC g a b) w))=entry (routeIn first (giveC g a b w)) := by
  decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Radix.Triple
