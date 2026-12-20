import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallyArray

/-!
Two physical gates for a truth table selector. Both sample one raw bit
at age eight. The fast gate changes c to (!c && input) in ten pulses.
The slow gate changes c to (c || input) in thirteen. The input is !d
because d names the original stock before the projection sites appear.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def fastTail := parse "101010000"
def slowTail := parse "11010010000"

def fast (d : Bool) (s : Tape) := load d (prefixTape fastTail s)
def slow (d : Bool) (s : Tape) := prefixTape [true] (load d (prefixTape slowTail s))

theorem fast_size : width fastTail=144 := by rfl
theorem slow_size : width slowTail=178 := by rfl

def trigger (c : Bool) :=
  digits (if c then "20021220002020122" else "2002020001220")

def start (c : Bool) :=
  digits (if c then "20122020021220002122120" else "201220200202001220122")

def inside : Bool → Bool → Trace
  | false,false => digits "02120121202002120021212122202"
  | false,true => digits "02120121202002120121212002121212"
  | true,false => digits "212122202021212122220121212020"
  | true,true => digits "21212220202121212220212212120202"

def finish : Bool → Bool → Trace
  | false,false => digits "202121212121212"
  | false,true => digits "2002020122212122"
  | true,false => digits "200122012201220"
  | true,true => digits "200202001212000"

theorem leading (c : Bool) : Works (register c) (trigger c) [true] 1 := by
  cases c <;> apply Field.single <;> decide +kernel

end Rule30.Selector
