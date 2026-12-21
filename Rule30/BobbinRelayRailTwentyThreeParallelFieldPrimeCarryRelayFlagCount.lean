import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorWalk

/-!
Compact literal counter. Both words restore the starting marker.
The extra pulse count is five for a high pin and zero otherwise.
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

namespace Flag

def digit (b : Bool) := if b then 1 else 0
def appendage : List Tile := [0,4,1,0,1,1,1,3,2,1,0,1,1,1,0,0,2,2,2,1,2]
def credit (b : Bool) : List Tile := 0::(Switch.bit (!b)++appendage)

private def pin0 : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨1,[],digits "200212200212212"⟩,
  ⟨1,[],digits "200212200122012212"⟩,
  ⟨1,[],digits "2002020021220122"⟩,
  ⟨3,[(14,digits "221201212201220212121212121212"),(14,digits "1212120202001212120202001220200212212002122"),(14,digits "0122012212000122012212000122012212002020202020202120202")],digits "200212200021221201212020201220"⟩,
  ⟨1,[],digits "20021220002122120121212121212"⟩,
  ⟨1,[],digits "20020201220021221200202002"⟩,
  ⟨1,[],digits "2002020001212122001212201220122"⟩,
  ⟨1,[],digits "2002020001220200202020212201220"⟩,
  ⟨1,[],digits "2002020001220122121220202122220"⟩,
  ⟨3,[(14,digits "221201212201220212012212012221200212212002122"),(14,digits "121212020200121212020200122020202020202122121212122121212")],digits "12221200212202122121222012201212"⟩,
  ⟨1,[(14,digits "22120121212020212212012121212121212212121212")],digits "200212200021221200012201222121212000122002120"⟩,
  ⟨1,[],digits "2002122000212212012120200121222021201221201212"⟩,
  ⟨1,[],digits "20020201220021221212020200001212000122002120"⟩,
  ⟨1,[],digits "200202000121212200121221212200020201220121221212"⟩,
  ⟨1,[],digits "20020200012202002020202122001212121222020122012200"⟩,
  ⟨1,[],digits "2002020001220122121220202122120122120012120122021212"⟩,
  ⟨1,[],digits "202121212121212121212020000012121220202120122012"⟩,
  ⟨1,[],digits "12202122121212200122012212020012202020202020212"⟩,
  ⟨1,[(14,digits "22120121212020202120122212121212121222012120202021212121212")],digits "2002122000212212002122120001220002020122202122121202001212020"⟩,
  ⟨2,[(14,digits "22120121220122120020212122202121222020200202121220012120202012222121220")],digits "20020200122020202020212202012201220200122012201220122012201212"⟩,
  ⟨2,[(14,digits "221201212201220212122120021212121212222021212212122012202021220122020202020")],digits "2001220122012200212120121212020202020212202012201212020020202021220"⟩,
  ⟨1,[],digits "200212201221200202020202021201220202122220212122121221200012200212020"⟩,
  ⟨3,[(14,digits "22120121220122120121220012120200121202001220122121212120021212220212012220122012")],digits "212012"⟩]

private def pin1 : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨3,[(14,digits "22120121220122120121220012120")],digits "212012"⟩,
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨4,[(14,digits "22120121220122120121220012120"),(14,digits "1212120202001212120202001212120202012212"),(14,digits "0122012212000122012212000122012212000122012202120200")],digits "200202001212020"⟩,
  ⟨1,[],digits "20020200122020202"⟩,
  ⟨1,[],digits "2021212121212121212"⟩,
  ⟨1,[],digits "200212221201220202120"⟩,
  ⟨2,[],digits "212012121212"⟩,
  ⟨1,[],digits "200122020212012"⟩,
  ⟨3,[(14,digits "2212012122012212002122120"),(14,digits "1212120202001212120202001212012212121212")],digits "2001220200202020"⟩,
  ⟨2,[(14,digits "221201212201221200212212002")],digits "20020200020212212"⟩,
  ⟨1,[],digits "20020200012121201212"⟩,
  ⟨1,[],digits "20212121220121221212"⟩,
  ⟨1,[],digits "200212221201220122212"⟩,
  ⟨2,[],digits "21201220202"⟩,
  ⟨1,[],digits "2001220122012"⟩,
  ⟨1,[],digits "200121202020"⟩,
  ⟨1,[],digits "2020202020"⟩,
  ⟨2,[(14,digits "221201212201222121222")],digits "200121212002"⟩,
  ⟨2,[(14,digits "22120121220122121220212")],digits "200202001220"⟩,
  ⟨2,[(14,digits "22120121220122021212212")],digits "2001220122012"⟩,
  ⟨1,[],digits "2002122012212002"⟩,
  ⟨3,[(14,digits "22120121220122120121220012120")],digits "212012"⟩]

theorem size (b : Bool) : span (credit b)=578 := by cases b <;> rfl

theorem add (b : Bool) :
    Trio.Panel (pattern 2) (pattern 2) (tape (credit b)) 578 (31+5*digit b) := by
  cases b
  · exact verify (ts:=credit false) (gs:=pin0) (by decide +kernel)
  exact verify (ts:=credit true) (gs:=pin1) (by decide +kernel)

def amount (v : List Bool) := (v.map digit).sum
def cards (v : List Bool) := v.flatMap credit

theorem width (v : List Bool) : span (cards v)=578*v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [cards,List.flatMap_cons,←cards,span_append,size,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem issue (v : List Bool) (hn : 2≤n) (h : Weight.State x n i 2)
    (l : drop x n=tape (cards v) s) :
    Weight.State x (n+578*v.length) (i+31*v.length+5*amount v) 2 ∧
      drop x (n+578*v.length)=s := by
  induction v generalizing n i with
  | nil => exact ⟨h,l⟩
  | cons b v ih =>
    rw [cards,List.flatMap_cons,←cards,tape_append] at l
    have d := (add b).after l
    have q := Weight.cross (add b) hn h l
    have f := ih (by omega) ⟨q.1,q.2⟩ d
    rw [List.length_cons,show amount (b::v)=digit b+amount v by rfl,
      show n+578*(v.length+1)=n+578+578*v.length by omega,
      show i+31*(v.length+1)+5*(digit b+amount v)=
        i+(31+5*digit b)+31*v.length+5*amount v by omega]
    exact f

end Flag

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
