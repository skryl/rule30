import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayPin

/-!
The relay stores an incoming bit even if that bit is set by intervention.
After nine ticks it takes fifteen more ticks to complete the two pulses
which restore the unread suffix. The remaining tiles spend twelve pulses
to turn the four possible markers into two reusable labels.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b d u : Bool}

def latch : List Tile := [0,1,0,0,0,0,0,2,3,1,2]
def rest : List Tile := [0,0,0,0,0,2,3,1,2]

private def hold00 : List Hop := [
  ⟨1,[],digits "122000202020202020"⟩,
  ⟨0,[],digits "20021220002020122212122212122"⟩,
  ⟨1,[],digits "20020201222121222012201212"⟩,
  ⟨1,[],digits "20212121220121202001212"⟩,
  ⟨1,[],digits "12202122120020201220"⟩,
  ⟨1,[(14,digits "22120121212020202120122121212")],digits "200212200021221200212212002122"⟩,
  ⟨3,[(14,digits "22120121220122120020212122202121222021212"),(14,digits "121212020200121212020200121201220200202020012120002")],digits "20012201220122202120121200"⟩,
  ⟨1,[],digits "2002122012212002120200020212"⟩,
  ⟨3,[(14,digits "2212012122012212012122001212000202122")],digits "212012"⟩]

private def hold01 : List Hop := [
  ⟨1,[],digits "2020202020200122002120"⟩,
  ⟨1,[],digits "122212122000212212"⟩,
  ⟨0,[],digits "2002122000202020122000212212"⟩,
  ⟨1,[],digits "20020201222121220121212122"⟩,
  ⟨1,[],digits "20212121220121202001212"⟩,
  ⟨2,[(14,digits "2212012122012222202120121201221212")],digits "20021212122201220121212"⟩,
  ⟨3,[(14,digits "2212012122012212002122120021212220212"),(14,digits "121212020200121212020200121201221212121200012200")],digits "2001220200202020212201212"⟩,
  ⟨1,[],digits "200212200122012202021212202"⟩,
  ⟨2,[(14,digits "2212012122012212002122121221212121212122")],digits "200202000202"⟩]

private def hold10 : List Hop := [
  ⟨1,[],digits "1220200202"⟩,
  ⟨0,[],digits "2002122000202020012"⟩,
  ⟨1,[],digits "20020201222121220"⟩,
  ⟨1,[],digits "2021212122012"⟩,
  ⟨1,[],digits "122021221200"⟩,
  ⟨1,[(14,digits "22120121212020202120122")],digits "2002122000212212002122120"⟩,
  ⟨3,[(14,digits "2212012122012212002021212220212122202"),(14,digits "1212120202001212120202001212012202002020200121200")],digits "200122012201222021201212"⟩,
  ⟨1,[],digits "20021220122120021202000202"⟩,
  ⟨3,[(14,digits "2212012122012212012122001212000202122")],digits "212012"⟩]

private def hold11 : List Hop := [
  ⟨1,[],digits "200202002122"⟩,
  ⟨1,[],digits "2021212220"⟩,
  ⟨1,[],digits "12200212"⟩,
  ⟨0,[],digits "200212200020201220"⟩,
  ⟨1,[],digits "200202012221212"⟩,
  ⟨2,[(14,digits "2212012122012202120122201220")],digits "20012201220122002120"⟩,
  ⟨3,[(14,digits "2212012122012212000012121201212"),(14,digits "121212020200121212020200121201212121220002")],digits "200121202001212020012"⟩,
  ⟨1,[],digits "200212212002020200212002"⟩,
  ⟨2,[(14,digits "2212012122012212002122202002121221212")],digits "200202000202"⟩]

def localWord (b u : Bool) := match b,u with
  | false,false => 0x22fc
  | false,true => 0x26fc
  | true,false => 0x23f1
  | true,true => 0x27f1

def first (b u : Bool) := digits (match b,u with
  | false,false => "221200212212012201220"
  | false,true => "2202121222021202001212"
  | true,false => "22121200202020"
  | true,true => "2202021212201220")

def second (b u : Bool) := digits (match b,u with
  | false,false => "202121220122012221212"
  | false,true => "200121212122120122201220"
  | true,false => "202021201212"
  | true,true => "2002122121212")

theorem store (b u : Bool) :
    Trio.Panel (second b u) (pattern (label u)) (tape rest) 206 12 := by
  cases b <;> cases u
  · exact verify (ts:=rest) (gs:=hold00) (by decide +kernel)
  · exact verify (ts:=rest) (gs:=hold01) (by decide +kernel)
  · exact verify (ts:=rest) (gs:=hold10) (by decide +kernel)
  · exact verify (ts:=rest) (gs:=hold11) (by decide +kernel)

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
