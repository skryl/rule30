import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicTile

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two equal-size records compute q AND x and q AND NOT x from
one literal site. The boundary record adds one pulse exactly when
q is high, and always resets q to true.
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

def tag (q : Bool) := Field.register (!q)
def update (q neg value : Bool) := q && (value ^^ neg)

private def path : Bool → Bool → Bool → List Hop
  | false,false,false => [
    ⟨2, digits "2212012122012212002020202", digits "2002020012120"⟩,
    ⟨1, [], digits "200202001220202"⟩,
    ⟨1, [], digits "202121212121212"⟩,
    ⟨1, [], digits "2002122212012202"⟩,
    ⟨1, [], digits "20020202021220"⟩,
    ⟨1, [], digits "20212201212"⟩,
    ⟨1, [], digits "1222220212"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,false,true => [
    ⟨2, digits "2212012122012202120122", digits "2001220122012"⟩,
    ⟨1, [], digits "2002122012212002"⟩,
    ⟨1, [], digits "200212200212212"⟩,
    ⟨1, [], digits "200212200122012212"⟩,
    ⟨1, [], digits "2002020021220122"⟩,
    ⟨1, [], digits "20212122202122"⟩,
    ⟨1, [], digits "1220021212212"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true,false => [
    ⟨2, digits "20021220122020021220002020122", digits "200202012221212"⟩,
    ⟨1, [], digits "2002020001220200202"⟩,
    ⟨1, [], digits "202121212120200212"⟩,
    ⟨1, [], digits "20021222120122020212"⟩,
    ⟨1, [], digits "2002020202122001220"⟩,
    ⟨1, [], digits "202122012121212122"⟩,
    ⟨1, [], digits "1222220212012212"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true,true => [
    ⟨2, digits "2002122012202002020001220", digits "20212121212"⟩,
    ⟨1, [], digits "200212221201220"⟩,
    ⟨1, [], digits "2002020202122"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨1, [], digits "2021212201220"⟩,
    ⟨1, [], digits "122000202020"⟩,
    ⟨0, [], digits "2002122000202012221212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,false,false => [
    ⟨2, digits "2212012122012212002020202", digits "2002020012120"⟩,
    ⟨2, digits "221201212201220212122202", digits "20012201220122"⟩,
    ⟨1, [], digits "200121202020"⟩,
    ⟨1, [], digits "2020202020"⟩,
    ⟨1, [], digits "122212122"⟩,
    ⟨1, [], digits "122212122120"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,false,true => [
    ⟨2, digits "2212012122012202120122", digits "2001220122012"⟩,
    ⟨2, digits "22120121220122120000121212", digits "20020200212200"⟩,
    ⟨1, [], digits "202121222021212"⟩,
    ⟨1, [], digits "1220021212212"⟩,
    ⟨0, [], digits "2002122000202012200212"⟩,
    ⟨1, [], digits "2002122000202012221212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,true,false => [
    ⟨2, digits "20021220122020021220002020122", digits "200202012221212"⟩,
    ⟨2, digits "2212012122012202120122201220", digits "20012201220122002120"⟩,
    ⟨1, [], digits "20012120202012222012"⟩,
    ⟨1, [], digits "202020202021212120"⟩,
    ⟨1, [], digits "1222121220122120"⟩,
    ⟨1, [], digits "122212122120020212"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true,true => [
    ⟨2, digits "2002122012202002020001220", digits "20212121212"⟩,
    ⟨2, digits "221201212201222220212012", digits "2002121212220"⟩,
    ⟨1, [], digits "2002020202"⟩,
    ⟨1, [], digits "20212201212"⟩,
    ⟨1, [], digits "1222220212"⟩,
    ⟨1, [], digits "12222202120122"⟩,
    ⟨0, [], digits "200212200020"⟩]

private def cleanup : Bool → List Hop
  | false => [
    ⟨2, digits "2212012122012212002020202", digits "2002020012120"⟩,
    ⟨1, [], digits "20212121220"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨1, digits "22120121212020202120", digits "2002122000212212002122"⟩,
    ⟨1, [], digits "2002122000212212012120"⟩,
    ⟨1, [], digits "20020201220021221212"⟩,
    ⟨1, [], digits "202121220002122202"⟩,
    ⟨1, [], digits "1220012200012200"⟩,
    ⟨0, [], digits "2002122000202020212012"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true => [
    ⟨2, digits "2212012122012202120122", digits "2001220122012"⟩,
    ⟨1, [], digits "200121202020"⟩,
    ⟨1, [], digits "2020202020"⟩,
    ⟨2, digits "221201212201222121222", digits "200121212002"⟩,
    ⟨1, [], digits "20021221212212"⟩,
    ⟨1, [], digits "200202002122"⟩,
    ⟨1, [], digits "2021212220"⟩,
    ⟨1, [], digits "12200212"⟩,
    ⟨0, [], digits "200212200020201220"⟩,
    ⟨1, [], digits "20020201222"⟩]

private theorem validGate (neg value q : Bool) :
    valid (tag (update q neg value)) (tag q) (gate neg value) (path neg value q)=true ∧
    weight (path neg value q)=8 := by
  cases neg <;> cases value <;> cases q <;> decide +kernel

private theorem validClose (q : Bool) :
    valid (tag true) (tag q) close (cleanup q)=true ∧ weight (cleanup q)=10+q.toNat := by
  cases q <;> decide +kernel

theorem check (neg value q : Bool) :
    Panel (tag q) (tag (update q neg value)) (assemble (gate neg value)) 144 8 := by
  obtain ⟨p,d⟩ := validGate neg value q
  rw [←d,←sizeGate neg value]
  exact verify p

theorem save (q : Bool) :
    Panel (tag q) (tag true) (assemble close) 186 (10+q.toNat) := by
  obtain ⟨p,d⟩ := validClose q
  rw [←d,←sizeClose]
  exact verify p

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
