import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagReserve

/-!
An amplifier for the six-count switch. Both output labels return
to state four. Only the nonzero label supplies four extra periods.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

def plate : List Tile := [3,2,1,0,1,1,1,0,0,1,0,2,0,0,2,3,2]

private def move0 : List Hop := [
  ⟨3,[(14,digits "2212012122012202120121200"),(14,digits "12121202020012121202020012202020202")],digits "122212002122"⟩,
  ⟨1,[(14,digits "22120121212020212212012")],digits "20021220002122120001220"⟩,
  ⟨1,[],digits "2002122000212212012120200"⟩,
  ⟨1,[],digits "20020201220021221212020"⟩,
  ⟨1,[],digits "20020200012121220012122"⟩,
  ⟨1,[],digits "200202000122020020202021220"⟩,
  ⟨1,[],digits "2002020001220122121220202122"⟩,
  ⟨1,[],digits "2021212121212121212120200"⟩,
  ⟨1,[],digits "12202122121212200122012"⟩,
  ⟨1,[],digits "122212122220121202001212020"⟩,
  ⟨0,[],digits "20021220002020201220000121212201222"⟩,
  ⟨2,[(14,digits "22120121220122120020202020202121212212121220")],digits "20020200121200012201222121212001212"⟩,
  ⟨1,[],digits "2021212122000202020202020202020"⟩,
  ⟨1,[],digits "12202122120021220202121221212"⟩,
  ⟨1,[(14,digits "221201212120202021201221200212122121212")],digits "2002122000212212002122120122201220121212"⟩,
  ⟨3,[(14,digits "221201212201221200202121222021212220202020200020212"),(14,digits "1212120202001212120202001212012202002020200121200020201220212")],digits "2001220122012220212012120020212121200"⟩,
  ⟨2,[(14,digits "2212012122012212000012121220121202002120021221212")],digits "20020200212"⟩]

private def move1 : List Hop := [
  ⟨3,[(14,digits "2212012122012212002122120"),(14,digits "1212120202001212120202001212012212121212")],digits "2001220200202020"⟩,
  ⟨2,[(14,digits "221201212201221200212212002")],digits "20020200020212212"⟩,
  ⟨1,[],digits "20020200012121201212"⟩,
  ⟨1,[],digits "20212121220121221212"⟩,
  ⟨1,[],digits "200212221201220122212"⟩,
  ⟨2,[],digits "21201220202"⟩,
  ⟨1,[],digits "2001220122012"⟩,
  ⟨1,[],digits "200121202020"⟩,
  ⟨1,[],digits "2020202020"⟩,
  ⟨1,[],digits "20021212212"⟩,
  ⟨1,[],digits "2002020122"⟩,
  ⟨2,[(14,digits "221201212201220212012")],digits "2001220122012"⟩,
  ⟨1,[],digits "200121202020"⟩,
  ⟨1,[],digits "2020202020"⟩,
  ⟨2,[(14,digits "221201212201222121222")],digits "200121212002"⟩,
  ⟨3,[(14,digits "22120121220122121220212"),(14,digits "12121202020012121202020012120122020")],digits "20012201220"⟩,
  ⟨2,[(14,digits "22120121220122120000")],digits "20020200212"⟩]

def extra (b : Bool) := if b then 0 else 4

theorem amplify (b : Bool) :
    Trio.Panel (pattern (Flag.code b)) (pattern 4) (tape plate) 416 (22+extra b) := by
  cases b
  · exact verify (ts:=plate) (gs:=move1) (by decide +kernel)
  exact verify (ts:=plate) (gs:=move0) (by decide +kernel)

def stretch (s : Tape) := tape plate (reserve 22 s)

theorem pass (hn : 2≤n) (h : Weight.State x n i (Flag.code b)) (d : drop x n=stretch s) :
    Weight.State (steps x 264) (n+416) (i+extra b) 4 ∧ drop (steps x 264) (n+416)=s :=
  Weight.move (amplify b) hn h d (by omega)

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
