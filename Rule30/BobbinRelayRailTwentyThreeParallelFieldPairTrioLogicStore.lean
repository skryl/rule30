import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicPins

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two stored bits in marker tails. The input pin is C versus AB at tick two.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

def prepare : List Tile := List.replicate 60 .a
def write : Bool → List Tile
  | false => [.b,.a,.b,.a,.a,.a,.a,.a]
  | true => [.b,.pin false,.a,.a,.a,.a,.a]

def first : List Tile := [.pin false,.a,.a,.b,.a,.a,.b,.b,.a,.pin false,.b,.a,.pin false,.b,.pin false,.b,.b,.b,.b,.b,.b,.b,.pin false,.a,.a,.a,.a]
def second : List Tile := [.b,.pin false,.a,.pin false,.pin false,.a,.pin false,.b,.a,.b,.a,.pin false,.a,.pin false,.pin false,.pin false,.b,.b,.b,.b,.a,.b,.b,.a,.a,.pin false,.b,.a,.b,.b,.a,.b,.pin false,.a,.pin false,.pin false,.b,.b,.b,.b,.a,.b,.b,.b,.b,.b,.b,.a,.b,.a,.pin false,.a,.b,.a,.a,.a,.a]

theorem sizePrepare : span prepare=840 := rfl
theorem sizeWrite (a : Bool) : span (write a)=124 := by cases a <;> rfl
theorem sizeFirst : span first=550 := rfl
theorem sizeSecond : span second=1208 := rfl

def ready := digits "20020201222121220002020002020021220012121220212121220012120001220012120200121201221201212212"
def single : Bool → Trace
  | false => digits "20020201222121222012201220021221201212121222212001212201220121221201220122012120021222201222012"
  | true => digits "2002020122212122012121212121212201220122012120200121222020202021222212012121202021212220212122012"

def both : Bool → Bool → Trace
  | false,false => digits "200202012221212220122012200212212012121212122120021221200212220200202001212120200212200121212020"
  | false,true => digits "20020201222121220121212121212122012201220122012201212020012121202021212121212200121220012120202"
  | true,false => digits "200202012221212220122012200212212002122120021222020021202021221212200020212212002121212121222212122001212220"
  | true,true => digits "200202012221212201212121212121220122012220212121212121212212020021220122020020202012201220000121212200212"

def earlier : Bool → Bool → Trace
  | false,false => digits "2002020122212121220122120020202020202012202121222021212212121212"
  | false,true => digits "200202012221212122012212002020202020202120121212002020021212121212201220"
  | true,false => digits "2002122000202012222202121221202020202001220122212122002122121212212"
  | true,true => digits "200212200020201222220212122120202020200122012221212200212212121212121202000202"

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
