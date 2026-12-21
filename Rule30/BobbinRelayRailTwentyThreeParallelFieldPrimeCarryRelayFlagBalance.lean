import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagCount

/-!
Convert a count of zero or five and its zero flag into a synchronized
control. The equalizer is shorter in time by exactly the live count
on the nonzero branch. The next NOR input starts at a fixed time.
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

def residue (b : Bool) := if b then 0 else 5
def boost (b : Bool) := if b then 46 else 41
def equalizer : List Tile := [0,0,3,1,0,0,0,0,0,0,3,1,0,0,1,3,2,1,0,0,4,1,1,0,4,0,0,1,0,2,1,2]
def adapter := equalizer++word

private def low : List Hop := [
  ⟨1,[],digits "202121212"⟩,
  ⟨1,[],digits "12202122"⟩,
  ⟨2,[(14,digits "22120121212020202120"),(14,digits "12121202020012121212212121212121212")],digits "20020200122020202000"⟩,
  ⟨1,[],digits "2002020012201220212122"⟩,
  ⟨1,[],digits "2021212121200020200"⟩,
  ⟨1,[],digits "12202122121202020"⟩,
  ⟨0,[],digits "200212200020202021220122020"⟩,
  ⟨1,[],digits "20020201222121220002122012"⟩,
  ⟨1,[],digits "20212121220122000122000"⟩,
  ⟨1,[],digits "1220212212002121201212"⟩,
  ⟨2,[(14,digits "221201212120202021201221212121200"),(14,digits "12121202020012121212212121212121212121212120")],digits "2002020012202020200012201220122"⟩,
  ⟨1,[],digits "20020200122012202121222021212120"⟩,
  ⟨1,[],digits "2021212121200020200012200212"⟩,
  ⟨1,[],digits "12202122121202020202021212"⟩,
  ⟨1,[],digits "1222121222201212120001212"⟩,
  ⟨2,[(14,digits "2212012121202020212221212122120000"),(14,digits "121212020200121212122121212121212120200212012")],digits "20020200122020202000021221212020"⟩,
  ⟨2,[(14,digits "221201212201220212122120021212122201220000")],digits "20012201220122002120020202001212"⟩,
  ⟨1,[],digits "200212201221200202020212122121212"⟩,
  ⟨1,[],digits "200212200212212000202012221200212"⟩,
  ⟨1,[],digits "2002020002020201221212002121212"⟩,
  ⟨3,[(14,digits "221201212201220212012120020202001212020012"),(14,digits "121212020200121212020200122020202020020202000021222020"),(14,digits "01220122120001220122120001220122120020201220122001212000212212002")],digits "2002122000212212002122120021220012200212"⟩,
  ⟨1,[],digits "20021220002122120121202020122012202120122"⟩,
  ⟨1,[],digits "200212200021221201212121212121201222012201220"⟩,
  ⟨1,[],digits "2002020122002122120020200202001212000202020"⟩,
  ⟨3,[(14,digits "22120121220122021201212020021200212121212020012120202"),(14,digits "1212120202001212120202001220202020212122212120020201222121220122"),(14,digits "01220122120001220122120001220122120020201220122002122121212200020202020212")],digits "200212200021221200212212121212001212020002020122"⟩,
  ⟨1,[],digits "20020201220021221212020202020202020000212220212"⟩,
  ⟨1,[],digits "20212122000212220212201212120200121202001212"⟩,
  ⟨1,[],digits "2002122121200202012222121212121212121212122120"⟩,
  ⟨1,[],digits "2002020021221201222121212220202120021202000"⟩,
  ⟨2,[(14,digits "221201212201220212121212121220012120202021220012121202020")],digits "2001220202120121212122012201220200202002122120"⟩,
  ⟨1,[],digits "2002122001220122021212202020202020012120002020122"⟩,
  ⟨2,[(14,digits "22120121220122120021221212212121212220122121212121212222120")],digits "200202000202"⟩]

private def high : List Hop := [
  ⟨1,[],digits "20020201222"⟩,
  ⟨1,[],digits "202121212"⟩,
  ⟨3,[(14,digits "221201212201222220212"),(14,digits "12121202020012121202020012122000")],digits "2001212"⟩,
  ⟨1,[],digits "200212212"⟩,
  ⟨1,[],digits "2002020"⟩,
  ⟨1,[],digits "20212"⟩,
  ⟨0,[],digits "200212201220122"⟩,
  ⟨1,[],digits "20021220002020"⟩,
  ⟨1,[],digits "200202012221212"⟩,
  ⟨1,[],digits "2021212122012"⟩,
  ⟨3,[(14,digits "221201212201222220212012"),(14,digits "121212020200121212020200121220001220")],digits "2001212120"⟩,
  ⟨1,[],digits "200212212122"⟩,
  ⟨1,[],digits "20020200212"⟩,
  ⟨1,[],digits "202121222"⟩,
  ⟨1,[],digits "20021221212"⟩,
  ⟨3,[(14,digits "2212012122012212002122"),(14,digits "12121202020012121202020012120122")],digits "2001220"⟩,
  ⟨2,[(14,digits "221201212201221200")],digits "2002020"⟩,
  ⟨1,[],digits "20020200"⟩,
  ⟨1,[],digits "2021212"⟩,
  ⟨1,[],digits "1220"⟩,
  ⟨3,[(14,digits "22120121212020"),(14,digits "121212020200121212122121212"),(14,digits "01220122120001220122120001220012120002")],digits "20012201220122"⟩,
  ⟨1,[],digits "2002122012212002"⟩,
  ⟨2,[],digits "2021212"⟩,
  ⟨1,[],digits "1220"⟩,
  ⟨3,[(14,digits "22120121212020"),(14,digits "121212020200121212122121212"),(14,digits "01220122120001220122120001220012120002")],digits "20012201220122"⟩,
  ⟨1,[],digits "200121202020"⟩,
  ⟨1,[],digits "2020202020"⟩,
  ⟨1,[],digits "20021212212"⟩,
  ⟨1,[],digits "2002020122"⟩,
  ⟨2,[(14,digits "221201212201220212012")],digits "2001220122012"⟩,
  ⟨1,[],digits "2002122012212002"⟩,
  ⟨3,[(14,digits "22120121220122120121220012120")],digits "212012"⟩]

theorem route (b : Bool) :
    Trio.Panel (register b) (pattern (label (!b))) (tape equalizer) 754 (boost b) := by
  cases b
  · exact verify (ts:=equalizer) (gs:=low) (by decide +kernel)
  exact verify (ts:=equalizer) (gs:=high) (by decide +kernel)

theorem adapterSize : span adapter=994 := by rfl

theorem balance (b : Bool) :
    Trio.Panel (register b) (prolonged (!b)) (tape adapter) 994 (boost b+14) := by
  have e : tape adapter=fun s => tape equalizer (block s) := by
    funext s
    rw [adapter,tape_append]
    rfl
  rw [e]
  exact (route b).follow (reach (!b))

theorem sync {a : Tape} (hn : 2≤n) (h : Running x n (residue b) b)
    (l : drop x n=tape adapter (Nor.stream a i)) :
    Nor.Ready (steps x 720) (n+994) b a i := by
  have d : drop (steps x (12*residue b)) n=tape adapter (Nor.stream a i) := by
    rw [Repeat.before,show trace _ _ _=stack _ from h.pulses,l,Weight.waiting,Nor.unchanged]
  obtain ⟨p,q⟩ := (balance b).issue hn h.mark d
  have w := Nor.Waiting.ready (b:=b) (a:=a) (i:=i) ⟨p,q,(balance b).after d⟩
  rw [←steps_add,show 12*residue b+12*(boost b+14)=720 by cases b <;> rfl] at w
  exact w

end Flag

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
