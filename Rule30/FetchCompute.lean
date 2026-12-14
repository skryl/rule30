import Rule30.FetchFan

/-!
On the lower ray the new pair first drives an in-place Toffoli.
Five ticks later an older bit controls another Toffoli at the
same address. When s is zero and the pair is left intact these
toggles cancel. One can change the intermediate result and test
its later effects on both the old address and the next command.
-/
namespace Rule30.Fetch
open Packet Plan.Packed Stride
open Forward.Cert (edit)

def toggle (s x y : Bool) := x ^^ (!s && y)
def erase (s b y z : Bool) := z ^^ (s || (b && y))
def send (s x y z : Bool) :=
  if s then x else if x then (!y && z) else !z

theorem intact (s a b : Bool) :
    erase s b b (toggle s a b)=(a ^^ s) ∧
    send s a b (toggle s a b)=pick (a,b) s := by decide +revert

namespace Cert

def address (s b : Bool) := if s then
    if b then parse "3131333333333133333331331331333133333333333333333333331331333"
    else parse "3131333333333133333331331331333133333313333333333313333333333"
  else if b then parse "1333333333333133313333333133133333333333333113333333333131333"
  else parse "13333333333331333133333331331333333333333333333333333333133"

def first := parse "133333131"
def second (s b y : Bool) :=
  if (s ^^ b) && (b == y) then parse "13" else parse "31"

def last (s b x y z : Bool) :=
  if !s && !b && !x && y && !z then
    parse "1133333331333333333333133331333331333333333333"
  else parse "1333333313333333133333333333331333333133313333"

def load (f d : Pair) (s x y : Bool) :=
  edit (edit (snap f d s 165) 645 x) 678 y
def mid (f d : Pair) (s x y : Bool) := evolve (load f d s x y) 21
def held (f d : Pair) (s x y z : Bool) :=
  edit (mid f d s x y) 645 z
def prior (f d : Pair) (s x y z : Bool) := evolve (held f d s x y z) 4

local instance (p : Pair → Prop) [∀ d, Decidable (p d)] :
    Decidable (∀ d, p d) :=
  decidable_of_iff (∀ a b : Bool, p (a,b))
    ⟨fun h d => h d.1 d.2, fun h a b => h (a,b)⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 1024

theorem costs :
    (∀ s b, elapsed (address s b)=165) ∧ elapsed (steps 6 2)=20 ∧
    elapsed first=21 ∧ (∀ s b y, elapsed (second s b y)=4) ∧
    (∀ s b x y z, elapsed (last s b x y z)=126) := by decide +kernel

theorem complement (f d : Pair) (s : Bool) :
    (evolve (snap f d s 138) 1).testBit 713=(!command s d.2) := by
  decide +revert +kernel

theorem widen (f d : Pair) (s : Bool) :
    checkSteps (snap f d s 165) 686 920 (block f d s) (address s d.2)=true := by
  decide +revert +kernel

theorem compute (f d : Pair) (s x y : Bool) :
    let r := load f d s x y
    let v := evolve r 20
    checkSteps v 648 686 r (steps 6 2)=true ∧
    v.testBit 645=(x ^^ s) ∧ v.testBit 646=(s || y) ∧ v.testBit 647=false ∧
    checkSteps (mid f d s x y) 654 686 r first=true ∧
    (mid f d s x y).testBit 645=toggle s x y := by decide +revert +kernel

theorem cleanup (f d : Pair) (s x y z : Bool) :
    let w := prior f d s x y z
    checkSteps w 648 654 (held f d s x y z) (second s d.2 y)=true ∧
    w.testBit 645=(!(z ^^ s)) ∧ w.testBit 646=(!(s || (d.2 && y))) ∧
    w.testBit 647=s ∧ (evolve w 1).testBit 645=erase s d.2 y z := by
  decide +revert +kernel

theorem forward (f d : Pair) (s x y z : Bool) :
    checkSteps (result f (send s x y z)) 462 654
      (held f d s x y z) (last s d.2 x y z)=true := by decide +revert +kernel

end Cert
end Rule30.Fetch
