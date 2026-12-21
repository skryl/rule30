import Rule30.GridRevisitMajorityTrailRotorGuard

/-!
Small exact windows for overriding only the generated 010 test at tick 30 on the active comparison pair. All continuations outside the supplied marker are open.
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

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}


namespace Rotor
variable {p : Field.Pair.Bits} {q : Triple}
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

open Ripple (history)
open Field.Pair.Trio

namespace Gate
variable {h b : Bool}

def port14 : Bool → Trace
  | false => digits "2002122012202021212220212122202002120202122"
  | true => digits "20021220122020212122202121221212121212"

def cut14 : Bool → List Cut
  | false => [(14,digits "221201212201221201212201222212012220122012200212220212"),(14,digits "12121202020012121202020012121202020012120020212002122202020202020")]
  | true => [(14,digits "221201212201221201212201222212012220121212122202"),(14,digits "121212020200121212020200121212020200121200202120121212122020")]

def port16 : Bool → Bool → Trace
  | false,false => digits "12221212002020"
  | false,true => digits "20002021221212"
  | true,false => digits "012201220"
  | true,true => digits "220122012"

def cut16 : Bool → Bool → List Cut
  | false,false => [(14,digits "1202021212121212121212212"),(14,digits "22120001220002122001220122021220121212")]
  | false,true => [(14,digits "12020212122202120121221212"),(14,digits "221200012200021220002020212212002122")]
  | true,false => [(14,digits "1202021212121212120"),(14,digits "2212000122000212200122012202122")]
  | true,true => [(14,digits "12020212122202121222021212"),(14,digits "221200012200021220002020212202021212")]

def port62 : Bool → Trace
  | false => digits "200121212012120200202020"
  | true => digits "20012121200212121212"


def past := digits "200212201220200212201220200212"
def pending := digits "201220200212201220"
def tail (z : Bool) := (feedback z).drop 2
def delivered (b z : Bool) : Triple := (!b,true,z)

theorem first (hn : 2≤n) (a : Mark x n (tripleCode (h,true,false)))
    (w : Window x n 14 (0x3e28 : Nat).testBit) : Mark x (n+14) (port14 h) :=
  parts_ok (cs:=[]) hn a w (by cases h <;> decide +kernel)

theorem second (hn : 2≤n) (a : Mark x n (port14 h))
    (w : Window x n 48 (0xf8bc62f18ba8 : Nat).testBit) : Mark x (n+48) past :=
  parts_ok (cs:=cut14 h) hn a w (by cases h <;> decide +kernel)

theorem opened (hn : 2≤n) (a : Mark x n ((port14 h).drop 30))
    (w : Window x n 2 ((!h).toNat+2*b.toNat).testBit) : Mark x (n+2) (port16 h b) :=
  parts_ok (cs:=[]) hn a w (by cases h <;> cases b <;> decide +kernel)

theorem changed (hn : 2≤n) (a : Mark x n (port16 h b))
    (w : Window x n 46 (0x3a8f8a3e44de : Nat).testBit) :
    Mark x (n+46) (pending ++ port62 b) :=
  parts_ok (cs:=cut16 h b) hn a w (by cases h <;> cases b <;> decide +kernel)

theorem span_tail (z : Bool) : span (tail z)=438 := by cases z <;> rfl

theorem decompose (z : Bool) (s : Tape) :
    tape (feedback z) s=Rec.concat (0x3e28 : Nat).testBit 14
      (Rec.concat (0xf8bc62f18ba8 : Nat).testBit 48 (tape (tail z) s)) := by
  cases z <;> rfl

theorem complete : pending.reverse++past.reverse=stack 4 := by decide +kernel

end Gate
end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
