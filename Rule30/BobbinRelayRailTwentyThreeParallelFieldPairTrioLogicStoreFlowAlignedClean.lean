import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAligned

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Twenty fixed A tiles carry the count plus fifteen pulses into the next marker.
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

namespace Aligned
open Field.Crystal

def clean : List Tile := List.replicate 20 .a

private def cert0 : List Hop :=
  [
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
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩]

private theorem back0 : Panel (tail 0) (label (code 0)) (assemble clean) 280 15 := by
  exact verify (gs:=cert0) (ts:=clean) (by decide +kernel)

private def cert1 : List Hop :=
  [
    ⟨1,[],digits "20122000212212122"⟩,
    ⟨1,[],digits "201220202120122"⟩,
    ⟨1,[],digits "202121222021212"⟩,
    ⟨1,[],digits "1220021212212"⟩,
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
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩]

private theorem back1 : Panel (tail 1) (label (code 1)) (assemble clean) 280 16 := by
  exact verify (gs:=cert1) (ts:=clean) (by decide +kernel)

private def cert2 : List Hop :=
  [
    ⟨1,[],digits "2012200001212121221202021220201222"⟩,
    ⟨1,[],digits "2012200212212000002020122121212"⟩,
    ⟨1,[],digits "2012200001212121212122021201212"⟩,
    ⟨1,[],digits "20122002122120001220021212212"⟩,
    ⟨1,[],digits "20122000012120202021201220122"⟩,
    ⟨1,[],digits "20122002122012121201220212"⟩,
    ⟨1,[],digits "20122000202020012122000"⟩,
    ⟨1,[],digits "20122021212212121212"⟩,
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

private theorem back2 : Panel (tail 2) (label (code 2)) (assemble clean) 280 17 := by
  exact verify (gs:=cert2) (ts:=clean) (by decide +kernel)

private def cert3 : List Hop :=
  [
    ⟨1,[],digits "2012200001212121221202012221200212202121222"⟩,
    ⟨1,[],digits "20122002122120000020202122121212120121212"⟩,
    ⟨1,[],digits "201220000121212121200212200121212122120"⟩,
    ⟨1,[],digits "20122002122120000212220212122202122012"⟩,
    ⟨1,[],digits "20122000012121220012201220122020012"⟩,
    ⟨1,[],digits "201220021221200212020002021221212"⟩,
    ⟨1,[],digits "20122000012120202120021221200212"⟩,
    ⟨1,[],digits "20122002122012120200121201212"⟩,
    ⟨1,[],digits "2012200020202002020122201220"⟩,
    ⟨1,[],digits "201220212122120122212121212"⟩,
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

private theorem back3 : Panel (tail 3) (label (code 3)) (assemble clean) 280 18 := by
  exact verify (gs:=cert3) (ts:=clean) (by decide +kernel)

private def cert4 : List Hop :=
  [
    ⟨1,[],digits "20122000012121212212020122212012202020201222201221212200"⟩,
    ⟨1,[],digits "20122002122120000020202122121221212122202121212201220"⟩,
    ⟨1,[],digits "20122000012121212120021220021222202120122120020202"⟩,
    ⟨1,[],digits "2012200212212000021222020122000012121220002020122"⟩,
    ⟨1,[],digits "20122000012121220012200212120202121221202001212"⟩,
    ⟨1,[],digits "201220021221200212120202121220202122202121212"⟩,
    ⟨1,[],digits "201220000121212202020202020202020202120202"⟩,
    ⟨1,[],digits "20122002122120121212122021220212212002122"⟩,
    ⟨1,[],digits "2012200001212002122222201220012201221200"⟩,
    ⟨1,[],digits "20122002122021222020122020020202020212"⟩,
    ⟨1,[],digits "201220000020201220212122120000021222"⟩,
    ⟨1,[],digits "20122012120020202020122012121200212"⟩,
    ⟨1,[],digits "20122012201222220122021201212002"⟩,
    ⟨1,[],digits "2012202020202020212121212121220"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩]

private theorem back4 : Panel (tail 4) (label (code 4)) (assemble clean) 280 19 := by
  exact verify (gs:=cert4) (ts:=clean) (by decide +kernel)

theorem back (hi : i≤4) : Panel (tail i) (label (code i)) (assemble clean) 280 (15+i) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl
  · exact back0
  · exact back1
  · exact back2
  · exact back3
  · exact back4

end Aligned

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
