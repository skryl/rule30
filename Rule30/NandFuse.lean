import Rule30.NandLifetime

/-!
A 498-cell instruction. At a common group of three right-moving
addresses it first writes a data bit and two controls, then applies
a reversible controlled OR to that data, then applies another
conditional OR. Its outgoing register computes a separate NAND.
-/
namespace Rule30.NandFuse
open Packet Plan.Packed Stride
open Forward.Cert (edit)
open NorPacket (triple)
open NandPair (nand)
set_option maxRecDepth 28000
set_option maxHeartbeats 12000000

abbrev Data := Bool × Bool
abbrev Program := Nat → Data

private def tiles (s : String) : Nat :=
  s.toList.foldr (fun c tail =>
    if c = 'A' then join 1 14 12365 tail else join 1 20 820045 tail) 0

/-- Arguments are data z and NAND operand y, in this order. -/
def packet : Data → Nat
  | (false,false) => tiles "ABAAABAABBBBABABBAABBAAAAAAABB"
  | (false,true)  => tiles "AABAAABBBBBAABAABBBAAABAAAAABB"
  | (true,false)  => tiles "AAAABABABBBBABABBAABBAAAAAAABB"
  | (true,true)   => tiles "AABAABABBBBAABAABBBAAABAAAAABB"

private def cuts (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n-loss ((a >>> (n-6)) &&& 63)
    (498+m) :: cuts m (evolve (a &&& ones n) 3) k

def reader : Machine Data Bool where
  width := 498
  ticks := 324
  size := 4
  command := packet
  state := Forward.state
  act := fun c x => nand x c.2
  lengths := fun c x => cuts 502 (join 1 498 (packet c) (Forward.state x)) 108

local instance (p : Data → Prop) [∀ c, Decidable (p c)] :
    Decidable (∀ c, p c) :=
  decidable_of_iff (∀ x y : Bool, p (x,y))
    ⟨fun h c => h c.1 c.2, fun h x y => h (x,y)⟩

theorem valid : reader.Valid := by constructor <;> decide +kernel

abbrev Ready := reader.Ready

/-- Bits 0, 3 and 4 will be changed by the joint test. -/
def context (x y z : Bool) :=
  (match x,y with
    | false,false => 1536
    | false,true => 22
    | true,false => 1326
    | true,true => 24) + (z ^^ x).toNat

namespace Cert

def block (d c : Data) (x : Bool) :=
  join 1 498 (packet d) (join 1 498 (packet c) (Forward.state x))

def result (d c : Data) (x : Bool) :=
  join 1 498 (packet d) (Forward.state (nand x c.2))

def k37 (x : Bool) := if x then 947 else 948
def t37 (d c : Data) (x b : Bool) := edit (evolve (block d c x) 37) 941 b
def t266 (d c : Data) (x b : Bool) := evolve (t37 d c x b) 229
def t277 (d c : Data) (x b : Bool) := evolve (t37 d c x b) 240
def p36 := List.replicate 12 true
def p37 := false :: p36
def p324 := [false,false] ++ List.replicate 95 true
def p266 (x y b : Bool) := parse (match x,y,b with
  | false,false,false => "13331333333313313333333333333113333133313333333333333333313333333331333333333333333"
  | false,false,true => "113333333333333333333333333333333333333331333333333333333333333313311333333333313"
  | false,true,false => "133313333333133133133333333333313333333333333333333333333333333331333333333333333"
  | false,true,true => "333333333333333313333333333333333333313313333331333313333333333133333333313333333"
  | true,false,false => "11333333333313313333333333333113333133313333333333333333313333333331333333333333333"
  | true,false,true => "11333333133133333333313333333333333333333331333333333333333333333313311333333333313"
  | true,true,false => "113333333333133133133333333333313333333333333333333333333333333331333333333333333"
  | true,true,true => "1133333313313313331333333133333333333333313313333331333313333333333133333333313333333")
def p277 (x y b : Bool) := parse (match x,y,b with
  | false,false,false => "1333133333331331333333333333311333313331333333333333333331333333333133133333133333333333"
  | false,false,true => "113333333333333333333333333333333333333331333333333333333333333313311333333333333333"
  | false,true,false => "133313333333133133133333333333333333333333333333333333333333333333333333333313333333"
  | false,true,true => "333333333333333313333333333333333333313313333331333333333333333313333333333133333333"
  | true,false,false => "1133333333331331333333333333311333313331333333333333333331333333333133133333133333333333"
  | true,false,true => "11333333133133333333313333333333333333333331333333333333333333333313311333333333333333"
  | true,true,false => "113333333333133133133333333333333333333333333333333333333333333333333333333313333333"
  | true,true,true => "1133333313313313331333333133333333333333313313333331333333333333333313333333333133333333")

theorem times (x y b : Bool) :
    elapsed p36 = 36 ∧ elapsed p37 = 37 ∧ elapsed (p266 x y b) = 229 ∧
    elapsed (p277 x y b) = 240 ∧ elapsed p324 = 287 := by
  decide +revert +kernel

theorem start (d c : Data) (x : Bool) :
    checkSteps (evolve (block d c x) 36) 944 1000 (block d c x) p36 = true ∧
    triple (evolve (block d c x) 36) 941 x ∧
    checkSteps (evolve (block d c x) 37) (k37 x) 1000 (block d c x) p37 = true := by
  decide +revert +kernel

theorem old (d c : Data) (x b : Bool) :
    checkSteps (t266 d c x b) 610 (k37 x) (t37 d c x b) (p266 x c.2 b) = true ∧
    (t266 d c x b).testBit 603 = c.1 ∧
    (evolve (t266 d c x b) 1).testBit 603 = !c.1 ∧
    (evolve (t266 d c x b) 1).testBit 607 = b := by
  decide +revert +kernel

theorem current (d c : Data) (x b : Bool) :
    checkSteps (t277 d c x b) 614 (k37 x) (t37 d c x b) (p277 x c.2 b) = true ∧
    agree 11 ((t277 d c x b) >>> 603) (context b c.2 c.1) = true := by
  decide +revert +kernel

theorem finish (d c : Data) (x b : Bool) :
    checkSteps (result d c b) 502 (k37 x) (t37 d c x b) p324 = true := by
  decide +revert +kernel

end Cert
end Rule30.NandFuse
