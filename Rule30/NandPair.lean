import Rule30.NorInfluence

/-!
A 466-site NAND instruction with two independently preloaded
command bits. All four command pairs work for both selectors.
The instruction uses just two compatible period-12 words.
-/
namespace Rule30.NandPair
open Packet Plan.Packed Stride Forward.Cert
open NorPacket (p9 p10 p36 p37 p312 triple)

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

abbrev Data := Bool × Bool

local instance (p : Data → Prop) [∀ c, Decidable (p c)] :
    Decidable (∀ c, p c) :=
  decidable_of_iff (∀ x y : Bool, p (x,y))
    ⟨fun h c => h c.1 c.2,fun h x y => h (x,y)⟩

private def tiles (s : String) : Nat :=
  s.toList.foldr (fun c tail =>
    if c = 'A' then join 1 14 12365 tail else join 1 20 820045 tail) 0

def packet : Data → Nat
  | (false,false) => tiles "ABAAAABABBAAAAABBBAABAAAAAABB"
  | (false,true)  => tiles "ABAAAABABBAAAAABAABAABBAAAABB"
  | (true,false)  => tiles "AABAAABAAAAABBABBBAABAAAAAABB"
  | (true,true)   => tiles "AABAAABAAAAABBABAABAABBAAAABB"

def nand (x y : Bool) := !(x && y)

private def cuts (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n-loss ((a >>> (n-6)) &&& 63)
    (466+m) :: cuts m (evolve (a &&& ones n) 3) k

def reader : Machine Data Bool where
  width := 466
  ticks := 312
  size := 4
  command := packet
  state := Forward.state
  act := fun c x => nand x c.1
  lengths := fun c x => cuts 470 (join 1 466 (packet c) (Forward.state x)) 104

theorem valid : reader.Valid := by
  constructor <;> decide +kernel

abbrev Ready := reader.Ready

/-- Every site below the cut depends at most on the left data bit.
Every site above it depends at most on the right data bit. -/
theorem separate (y z : Bool) :
    agree 220 (packet (y,z)) (packet (y,false)) = true ∧
    packet (y,z) >>> 220 = packet (false,z) >>> 220 := by
  decide +revert +kernel

namespace Cert

def block (d c : Data) (x : Bool) :=
  join 1 466 (packet d) (join 1 466 (packet c) (Forward.state x))

def result (d c : Data) (b : Bool) := join 1 466 (packet d) (Forward.state (nand b c.1))

def k10 (x : Bool) := if x then 923 else 922
def k37 (a : Bool) := if a then 883 else 884

def t9 (d c : Data) (x : Bool) := evolve (block d c x) 9
def t10 (d c : Data) (x a : Bool) := edit (evolve (block d c x) 10) 918 a
def t36 (d c : Data) (x a : Bool) := evolve (t10 d c x a) 26
def t37 (d c : Data) (x a b : Bool) := edit (evolve (t10 d c x a) 27) 877 b
def t155 (d c : Data) (x a b : Bool) := evolve (t37 d c x a b) 118
def t160 (d c : Data) (x a b : Bool) := evolve (t37 d c x a b) 123

def p155 := parse "113331313333333333333333333333333333333333"
def p160 (z a b : Bool) := parse (match z,a,b with
  | false,false,false => "3333113131313313313333313311331331313313311113133333113"
  | false,false,true  => "113331113133331333131313113331333133331111133331113313313"
  | false,true,false  => "111113313133313313313333313311331331313313311113133333113"
  | false,true,true   => "1131313133133133333333311331333133331111133331113313313"
  | true,false,false  => "333311313131333313311333333313313133331333313333311"
  | true,false,true   => "113331113133331333333133133133113113113331311113331333131"
  | true,true,false   => "11111331313331333313311333333313313133331333313333311"
  | true,true,true    => "1131313133133133333111331313313333113333331331331333111")

theorem times (z a b : Bool) : elapsed p155 = 118 ∧ elapsed (p160 z a b) = 123 := by
  decide +revert +kernel

theorem start (d c : Data) (x : Bool) :
    checkSteps (t9 d c x) 921 936 (block d c x) p9 = true ∧
    triple (t9 d c x) 918 x ∧
    checkSteps (evolve (block d c x) 10) (k10 x) 936 (block d c x) (p10 x) = true := by
  decide +revert +kernel

theorem middle (d c : Data) (x a : Bool) :
    checkSteps (t36 d c x a) 880 (k10 x) (t10 d c x a) (p36 x a) = true ∧
    triple (t36 d c x a) 877 a ∧
    checkSteps (evolve (t10 d c x a) 27) (k37 a) (k10 x) (t10 d c x a) (p37 x a) = true := by
  decide +revert +kernel

theorem old (d c : Data) (x a b : Bool) :
    checkSteps (t155 d c x a b) 709 (k37 a) (t37 d c x a b) p155 = true ∧
    (t155 d c x a b).testBit 681 = c.1 ∧
    (t155 d c x a b).testBit 708 = c.2 := by
  decide +revert +kernel

theorem new (d c : Data) (x a b : Bool) :
    checkSteps (t160 d c x a b) 710 (k37 a) (t37 d c x a b) (p160 c.2 a b) = true ∧
    triple (t160 d c x a b) 680 (c.1 ^^ b) ∧
    triple (t160 d c x a b) 707 (!(c.2 ^^ b)) := by
  decide +revert +kernel

theorem finish (d c : Data) (x a b : Bool) :
    checkSteps (result d c b) 470 (k37 a) (t37 d c x a b) p312 = true := by
  decide +revert +kernel

end Cert
end Rule30.NandPair
