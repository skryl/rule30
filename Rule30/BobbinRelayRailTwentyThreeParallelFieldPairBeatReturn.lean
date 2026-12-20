import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatSelect

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A common 44-cell extension accepts the active-high gate, including assignments made at its raw result. The extension starts at a designated visit. Its western continuation can be arbitrary.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

namespace Return
open Link

def head (b c : Bool) := placed b true c+0x79d74d283580
def low (b c : Bool) := head b c%8
def before : Bool → Bool → Trace
  | false,false => (digits "20202121").reverse
  | false,true => (digits "01212220").reverse
  | true,false => (digits "20202122").reverse
  | true,true => (digits "01212212").reverse

def edge : Bool → Bool → Trace
  | false,false => digits "22012"
  | false,true => digits "20202"
  | true,false => digits "02021212"
  | true,true => digits "1212220"

def active (a b c : Bool) := c ^^ (b && a)
def target (a b c z : Bool) :=
  (Repeat.manyBits (before a b) (head b c/8)%2^45)/2*2+z.toNat
def lead := (digits "12212122").reverse
def prior := (digits "012201220122012120012122012").reverse
def finish := parse "1010000"
def message (a b c z : Bool) := if z then digits "212002" else
  if a && !b && !c then digits "21201222" else digits "2120121"
def inlet (s : Tape) := prefixTape finish (reserve 6 s)
def stock (b c : Bool) (s : Tape) :=
  Rec.concat (head b c).testBit 48 (Repeat.unscan lead (Repeat.unscan prior (inlet s)))

theorem enter (a b c : Bool) :
    examine 1 (low b c) [] (register a) ((before a b).reverse++edge a b)=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem settle (a b c : Bool) :
    examine 43 (head b c/8) [] (before a b).reverse lead.reverse=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem transfer (a b c : Bool) :
    Repeat.manyBits (before a b) (head b c/8)%2^45=target a b c (active a b c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

def first : Bool → Bool → Bool → Bool → Trace
  | false,false,false,false => digits "221201222120122"
  | false,false,false,true => digits "2212012221212122"
  | false,false,true,false => digits "22121220002122"
  | false,false,true,true => digits "221212200012200212"
  | false,true,false,false => digits "221212200021220"
  | false,true,false,true => digits "221212200020201222"
  | false,true,true,false => digits "2212122120002122"
  | false,true,true,true => digits "22121221201220"
  | true,false,false,false => digits "2212012220121212122"
  | true,false,false,true => digits "2212012221200212212"
  | true,false,true,false => digits "221212201220200212"
  | true,false,true,true => digits "221212200122012222"
  | true,true,false,false => digits "22121220002122202"
  | true,true,false,true => digits "22121220012202121212"
  | true,true,true,false => digits "221212201212120"
  | true,true,true,true => digits "22121220021221212020"

def second : Bool → Bool → Bool → Bool → Trace
  | false,false,false,false => digits "12121220212201212212122120"
  | false,false,false,true => digits "121212202122012122121212"
  | false,false,true,false => digits "12121220212201212212120202"
  | false,false,true,true => digits "12121220212201212212121212012"
  | false,true,false,false => digits "121212202122012122121202020"
  | false,true,false,true => digits "121212202122012122121212002"
  | false,true,true,false => digits "1212122021220121221212200"
  | false,true,true,true => digits "121212202122012122121212"
  | true,false,false,false => digits "1212122021220121221201220202020"
  | true,false,false,true => digits "12121220212201212212122220212122"
  | true,false,true,false => digits "121212202122012122121220122"
  | true,false,true,true => digits "121212202122012122121222012"
  | true,true,false,false => digits "12121220212201212212120202120"
  | true,true,false,true => digits "1212122021220121221212220122000"
  | true,true,true,false => digits "12121220212201212212120202"
  | true,true,true,true => digits "121212202122012122120202020202"


theorem check1 (a b c z : Bool) :
    examine 13 (target a b c z%2^15) [] (edge a b) (first a b c z)=true := by
  cases a <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem check2 (a b c z : Bool) :
    examine 13 (target a b c z/2^15%2^15) [] (first a b c z) (second a b c z)=true := by
  cases a <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem check3 (a b c z : Bool) :
    examine 13 (target a b c z/2^30%2^15) [] (second a b c z)
      (prior.reverse++message a b c z)=true := by
  cases a <;> cases b <;> cases c <;> cases z <;> decide +kernel

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
