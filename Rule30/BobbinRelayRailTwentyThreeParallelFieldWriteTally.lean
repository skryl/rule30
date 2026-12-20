import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A signed unit step on a register whose value is twice the
number of remaining pulses plus one carry bit. The sign and
operand are independent. Both signs have identical geometry.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


def finish (sub : Bool) :=
  parse (if sub then "010000001011100010" else "100010010101010000")

def gain (sub d c : Bool) : Nat :=
  if sub then 16-(d && !c).toNat else 16+(d && c).toNat

def block (sub d : Bool) (s : Tape) :=
  prefixTape [false] (load d (prefixTape (finish sub) s))

theorem span (sub : Bool) : width (finish sub)=288 := by cases sub <;> rfl

theorem floor (sub d c : Bool) : 15≤gain sub d c := by
  cases sub <;> cases d <;> cases c <;> decide

theorem amount (sub d c : Bool) :
    2*(3+gain sub d c)+(c ^^ d).toNat+(sub && d).toNat =
      38+c.toNat+(!sub && d).toNat := by
  cases sub <;> cases d <;> cases c <;> rfl

theorem ready (sub d : Bool) (a : Stable s) : Stable (block sub d s) := by
  apply prepend
  unfold Stable
  rw [passive]
  exact congrArg (load d) (prepend _ a)

theorem endStock (p : drop x n=block sub d s) : drop x (n+336)=s := by
  have h : drop x (n+14)=load d (prefixTape (finish sub) s) := Field.endStock p
  have q : drop x (n+14+34)=prefixTape (finish sub) s := by
    rw [Rec.split,h,load,Rec.tail]
  rw [show n+336=n+14+34+width (finish sub) by rw [span]]
  exact Field.endStock q

def tip : Bool → Trace
  | false => digits "202121212"
  | true => digits "20020201222"

def start : Bool → Trace
  | false => digits "20122020012201220"
  | true => digits "201220200202001220"

def inside : Bool → Bool → Trace
  | false,false => digits "021201212020021201212200"
  | false,true => digits "02120121202002120021212122"
  | true,false => digits "212122202021212122201220122"
  | true,true => digits "212122202021212122220121212"

def endWord : Bool → Bool → Trace
  | false,false => digits "200202020"
  | false,true => digits "20212121212"
  | true,false => digits "2002121212"
  | true,true => digits "2001220122012"

theorem front (c : Bool) : Works (register c) (tip c) [false] 1 := by
  cases c <;> apply single <;> decide +kernel

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
