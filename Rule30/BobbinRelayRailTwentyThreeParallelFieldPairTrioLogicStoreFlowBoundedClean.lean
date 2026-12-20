import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowBounded

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The same sixteen passive A tiles normalize all five incoming traces. The pulse gains are 12 plus the incoming count.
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

namespace Flow

namespace Bounded
open Field.Crystal
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)

def clean : List Tile := List.replicate 16 .a

private def cert0 : List Hop :=
  [
    ⟨1,[],digits "2021212220"⟩,
    ⟨1,[],digits "12200212"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private theorem back0 : Panel (tail 0) (label (code 0)) (assemble clean) 224 12 := by
  exact verify (gs:=cert0) (ts:=clean) (by decide +kernel)

private def cert1 : List Hop :=
  [
    ⟨1,[],digits "201220002122202012201220"⟩,
    ⟨1,[],digits "2012202021200212220212"⟩,
    ⟨1,[],digits "2021212220202020202"⟩,
    ⟨1,[],digits "122002121221212"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩]

private theorem back1 : Panel (tail 1) (label (code 1)) (assemble clean) 224 13 := by
  exact verify (gs:=cert1) (ts:=clean) (by decide +kernel)

private def cert2 : List Hop :=
  [
    ⟨1,[],digits "201220021220202121212002122012201212"⟩,
    ⟨1,[],digits "20122000012121220202121202001220"⟩,
    ⟨1,[],digits "201220021221201212120202021222"⟩,
    ⟨1,[],digits "20122000012120021221212121212"⟩,
    ⟨1,[],digits "201220021220212212120202122"⟩,
    ⟨1,[],digits "2012200000202020202122202"⟩,
    ⟨1,[],digits "2012201212000202012221212"⟩,
    ⟨1,[],digits "2012201220122202001212"⟩,
    ⟨1,[],digits "2012202020202021212"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩]

private theorem back2 : Panel (tail 2) (label (code 2)) (assemble clean) 224 14 := by
  exact verify (gs:=cert2) (ts:=clean) (by decide +kernel)

private def cert3 : List Hop :=
  [
    ⟨1,[],digits "201220021220201220212122121212120122020020202"⟩,
    ⟨1,[],digits "20122000012200212212001212020012120122012201220"⟩,
    ⟨1,[],digits "201220021221200212121222020202020122202001212"⟩,
    ⟨1,[],digits "20122000012121220212020012200212212002021212"⟩,
    ⟨1,[],digits "20122002122120021212121201212020201220122"⟩,
    ⟨1,[],digits "20122000012121220212020012120122202001212"⟩,
    ⟨1,[],digits "20122002122120021212121222021220202120"⟩,
    ⟨1,[],digits "20122000012121220212122120200202020"⟩,
    ⟨1,[],digits "2012200212212002120121212002121212"⟩,
    ⟨1,[],digits "201220000121202020200202012221212"⟩,
    ⟨1,[],digits "20122002122012122121212121220212"⟩,
    ⟨1,[],digits "20122000202020202020020202020"⟩,
    ⟨1,[],digits "20122021212201220201220212"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩]

private theorem back3 : Panel (tail 3) (label (code 3)) (assemble clean) 224 15 := by
  exact verify (gs:=cert3) (ts:=clean) (by decide +kernel)

private def cert4 : List Hop :=
  [
    ⟨1,[],digits "2012200212202012202121221212120021222120021200212212122120"⟩,
    ⟨1,[],digits "201220000122002122120012120200012200001212122002122020212"⟩,
    ⟨1,[],digits "20122002122120021212122202021201212122012200012200212"⟩,
    ⟨1,[],digits "20122000012121220212020012121212121202020202001212"⟩,
    ⟨1,[],digits "20122002122120021212121220002122121212121212222"⟩,
    ⟨1,[],digits "201220000121212202120200121212020122012221212"⟩,
    ⟨1,[],digits "2012200212212002121212122012200122021212212"⟩,
    ⟨1,[],digits "20122000012121220212020012120121212121212"⟩,
    ⟨1,[],digits "201220021221200212121212220212200122000"⟩,
    ⟨1,[],digits "20122000012121220212122120200121221212"⟩,
    ⟨1,[],digits "201220021221200212012121200212121212"⟩,
    ⟨1,[],digits "201220000121202020200202012221212"⟩,
    ⟨1,[],digits "20122002122012122121212121220212"⟩,
    ⟨1,[],digits "20122000202020202020020202020"⟩,
    ⟨1,[],digits "20122021212201220201220212"⟩,
    ⟨1,[],digits "202121212"⟩]

private theorem back4 : Panel (tail 4) (label (code 4)) (assemble clean) 224 16 := by
  exact verify (gs:=cert4) (ts:=clean) (by decide +kernel)

theorem back (hi : i≤4) : Panel (tail i) (label (code i)) (assemble clean) 224 (12+i) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl
  · exact back0
  · exact back1
  · exact back2
  · exact back3
  · exact back4

end Bounded

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
