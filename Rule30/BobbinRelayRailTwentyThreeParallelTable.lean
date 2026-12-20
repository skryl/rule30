import Rule30.BobbinRelayRailTwentyThreeParallelRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every truth table of three inputs occurs in the first 14 ordinary
rows after each synchronization date. Truth-table entry 4s+2a+b
refers to the shared selector s and the two bits a,b of this tile.
Choosing a table only changes the sampled position and time.
-/

abbrev Op := Fin 256

def output (op : Op) (s a b : Bool) :=
  op.val.testBit (4*s.toNat+2*a.toNat+b.toNat)

/-- Each 13-bit address consists of a 4-bit delay and 9-bit offset. -/
def addresses : Nat :=
  0x6e803005620e02108d4ca28f8076a3140e24e3001290050801b028001806001a16f095c05e23d16701fc89604502c801041e24d008805402608613e09e08d80d105581ac52a2530078af045462800403240e800a48081b410204a035032805c03a03f004058220102402781d605b04908b85a60af02681c81d2e8907e02c095a09504c02c45b40ae01510d8c96036029a96054c0cd01e00c899625803610bc5cc251037092c842840423029817002104b315815408515c923c86e04702d021c1320d622001bc93404927a807d96a025179835c08c040046090097088506e0a1411607d028808048e65002a09e8c760b433e996206607902088841a604f55c809d1180280538ab00442d401e91d503c229038012c47809a22902e412e23604801d805a0f2d3b03b149a01e034009009807c03489204e40fb000831c83a00001600a41a86b902f109c1b4a3100b00340120030619114cca0c101300e6072267140b2e812622f10a801c41001220e030814621b459839448264202b832c08805603d10980c20ad0870ac000a0c007202cc4a003522880f89c0083080802c11a10a

def offset (op : Op) := (addresses >>> (13*op.val))%512
def delay (op : Op) := (addresses >>> (13*op.val+9))%16

theorem complete (op : Op) :
    offset op<372 ∧ delay op≤13 ∧
      ∀s a b : Bool,(work a b (delay op+2*s.toNat)).testBit (offset op)=output op s a b := by
  revert op;decide +kernel

theorem compute (k : Nat) (s : Bool) (a b : Data) {i n : Nat} (h : i≤n) (op : Op) :
    frame (install k s a b) (stamp k n+delay op) (lane i (offset op))=
      output op s (a i) (b i) := by
  obtain ⟨u,l,w⟩ := complete op
  rw [sample k s a b h u (by omega),w]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
