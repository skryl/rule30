import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalf

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Eleven passive A tiles give eight extra pulses plus the integer quotient, and a label carrying the low bit.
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

namespace Half

def clean : List Tile := List.replicate 11 .a

private def cert0 : List Hop :=
  [
    ⟨1,[],digits "122020"⟩,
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

private theorem back0 : Panel (tail 0) (label (code 0)) (assemble clean) 154 8 := by
  exact verify (gs:=cert0) (ts:=clean) (by decide +kernel)

private def cert1 : List Hop :=
  [
    ⟨1,[],digits "2020212"⟩,
    ⟨1,[],digits "122020"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩]

private theorem back1 : Panel (tail 1) (label (code 1)) (assemble clean) 154 8 := by
  exact verify (gs:=cert1) (ts:=clean) (by decide +kernel)

private def cert2 : List Hop :=
  [
    ⟨1,[],digits "20021221202020202"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩]

private theorem back2 : Panel (tail 2) (label (code 2)) (assemble clean) 154 9 := by
  exact verify (gs:=cert2) (ts:=clean) (by decide +kernel)

private def cert3 : List Hop :=
  [
    ⟨1,[],digits "201220121202020012120200122012202"⟩,
    ⟨1,[],digits "201220121212121212120200212002122"⟩,
    ⟨1,[],digits "2012201220012120202020202020212"⟩,
    ⟨1,[],digits "2012202021201212121220122020"⟩,
    ⟨1,[],digits "20212122201220122012201212"⟩,
    ⟨1,[],digits "1220021220202121221212020"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩]

private theorem back3 : Panel (tail 3) (label (code 3)) (assemble clean) 154 9 := by
  exact verify (gs:=cert3) (ts:=clean) (by decide +kernel)

private def cert4 : List Hop :=
  [
    ⟨1,[],digits "2012200212212012121212222012121212120202"⟩,
    ⟨1,[],digits "2012200001212002122220122120121200202"⟩,
    ⟨1,[],digits "2012200212202122121222012212121212"⟩,
    ⟨1,[],digits "2012200000202020202021220121212"⟩,
    ⟨1,[],digits "201220121200020200122012201212"⟩,
    ⟨1,[],digits "201220122012220121202020212"⟩,
    ⟨1,[],digits "201220202020202020202020"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private theorem back4 : Panel (tail 4) (label (code 4)) (assemble clean) 154 10 := by
  exact verify (gs:=cert4) (ts:=clean) (by decide +kernel)

private def cert5 : List Hop :=
  [
    ⟨1,[],digits "2012200212212012122012121200212121212122220122121220202"⟩,
    ⟨1,[],digits "20122000012120002020122212002122120001212000121202020"⟩,
    ⟨1,[],digits "201220021220121221212220212012121202020212121212121212"⟩,
    ⟨1,[],digits "2012200020202020202012222012212002020201222012201220"⟩,
    ⟨1,[],digits "2012202121220122020212002122220122002122120121212"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩]

private theorem back5 : Panel (tail 5) (label (code 5)) (assemble clean) 154 10 := by
  exact verify (gs:=cert5) (ts:=clean) (by decide +kernel)

theorem back (hi : i≤5) :
    Panel (tail i) (label (code i)) (assemble clean) 154 (8+i/2) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl
  · exact back0
  · exact back1
  · exact back2
  · exact back3
  · exact back4
  · exact back5

end Half

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
