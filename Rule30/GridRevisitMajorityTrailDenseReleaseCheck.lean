import Rule30.GridRevisitMajorityTrailSelect
import Rule30.GridRevisitMajorityTrailDenseNineGate

/-!
The same 361 additional rays below the four register controls route the second generated result. All sixteen combinations of both generated-site replacements share all 528 earlier trits. Only the last trit depends on the final bit.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Release
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def head (a b : Bool) :=
  0x20ce5c6af47e23161153f90e51607d12500d8a0762dcae9170aec4dae129bc5c19a79042eb9cb6a930022c9902a8ad23d ||| (b.toNat<<<21) ||| (a.toNat<<<22)

def one := digits "22212121212122012122121212122202020200212200122012202122002120202121212121212202020202021222020212122000202012201220212122201221"
def two := digits "21212120202020202012222202121212121220212212120202020202020202020202020200202012220121212002122220122121212221212000122000202012"
def three := digits "22121200002122120021221200212122121220202121221212122202121212121212121212002122212122202001212201220200202121222020202120121212122020212122120020212121212122121212012200122020212212002121200212121212121212121202002122000202122212122000212212020202021201212002122120121212"
def sign (z : Bool) := if z then cold else warm

def walk : Nat → Nat → Nat
  | 0,w=>w
  | k+1,w=>walk k (Repeat.nextBits cold w)

def set (w i : Nat) (z : Bool) := w ^^^ ((w.testBit i ^^ z).toNat<<<i)

def first (a b : Bool) := walk 128 (head a b)
def second (a b v : Bool) := walk 128 (set (first a b) 23 v)

theorem lengths : one.length=128 ∧ two.length=128 ∧ three.length=272 := by decide +kernel

theorem early : ∀a b : Bool,
    Live.fits 384 (head a b) one=true ∧ (first a b).testBit 23=a := by
  decide +kernel

theorem mid : ∀a b v : Bool,
    Live.fits 384 (set (first a b) 23 v) two=true ∧ (second a b v).testBit 24=(!b && !v) := by
  decide +kernel

theorem late : ∀a b v z : Bool,
    Live.fits 384 (set (second a b v) 24 z) (three++[sign z])=true := by
  decide +kernel

end Trail.Release

end Rule30.Grid.Revisit.Majority
