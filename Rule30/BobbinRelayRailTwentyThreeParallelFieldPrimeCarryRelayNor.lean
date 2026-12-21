import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayOrbit

/-!
A third return field converts the selector's three-way label into
the output bit itself. Inserting the original inverter before the
selector computes NOR. One record takes 1092 rays and 768 ticks.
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

namespace Nor

def nextBit (b d : Bool) := enabled (!b) d

theorem truth (b d : Bool) : nextBit b d=(!(b || d)) := by cases b <;> cases d <;> rfl

def finish : List Tile := [2,0,1,0,0,2,0,0,0,2,1,1,0,2,1,2]

private def back2 : List Hop := [
  ⟨2,[(14,digits "2212012122012122")],digits "1222"⟩,
  ⟨0,[],digits "20021220002020"⟩,
  ⟨1,[],digits "200212200020201222"⟩,
  ⟨1,[],digits "2002020122212122"⟩,
  ⟨1,[],digits "2021212122012"⟩,
  ⟨2,[(14,digits "221201212201222220212012")],digits "2002121212220"⟩,
  ⟨1,[],digits "2002020202"⟩,
  ⟨1,[],digits "20212201212"⟩,
  ⟨1,[],digits "1222220212"⟩,
  ⟨1,[(14,digits "22120121212020012120200")],digits "20021220002122120020212212"⟩,
  ⟨1,[],digits "20021220002122120121202020"⟩,
  ⟨1,[],digits "20021220002122120121212121212"⟩,
  ⟨1,[],digits "20020201220021221200202002"⟩,
  ⟨2,[(14,digits "221201212201220212012120200212002121212")],digits "200122012201221212002020122"⟩,
  ⟨1,[],digits "2002122012212002020202121212221212"⟩,
  ⟨3,[(14,digits "221201212201221201212200121202001220021221212")],digits "2120122121212121212"⟩]

private def back3 : List Hop := [
  ⟨2,[(14,digits "2212012122012202120121200")],digits "2001220122012"⟩,
  ⟨1,[],digits "200121202020"⟩,
  ⟨1,[],digits "200212212001212"⟩,
  ⟨1,[],digits "20020200212212"⟩,
  ⟨1,[],digits "202121222021212"⟩,
  ⟨2,[(14,digits "22120121220122221201222012")],digits "200202012201212"⟩,
  ⟨1,[],digits "202121220122"⟩,
  ⟨1,[],digits "122000202"⟩,
  ⟨0,[],digits "200212200020201222"⟩,
  ⟨2,[(14,digits "22120121220122120020202020212")],digits "20020200121200012"⟩,
  ⟨1,[],digits "200202001220202020"⟩,
  ⟨1,[],digits "200202001220122021212"⟩,
  ⟨1,[],digits "202121212120002020"⟩,
  ⟨2,[(14,digits "221201212201222220212012212")],digits "2002121212220202"⟩,
  ⟨1,[],digits "20021220012201220"⟩,
  ⟨2,[(14,digits "221201212201221200212212122")],digits "200202000202"⟩]

private def back4 : List Hop := [
  ⟨2,[(14,digits "221201212201220212121212")],digits "200122020212"⟩,
  ⟨1,[],digits "200202020"⟩,
  ⟨1,[],digits "200202000202"⟩,
  ⟨1,[],digits "2021212201220"⟩,
  ⟨1,[],digits "122000202020"⟩,
  ⟨1,[(14,digits "2212012121202001212020")],digits "200212200021221200202"⟩,
  ⟨1,[],digits "2002020122002122120"⟩,
  ⟨1,[],digits "2021212200021222"⟩,
  ⟨1,[],digits "12200122000"⟩,
  ⟨1,[(14,digits "22120121212020021201212")],digits "20021220002122120121212"⟩,
  ⟨1,[],digits "2002122000212212012121212"⟩,
  ⟨1,[],digits "200212200021221201212121220"⟩,
  ⟨1,[],digits "2002020122002122120020200"⟩,
  ⟨2,[(14,digits "22120121220122021201212020021200212")],digits "200122012201221212002020"⟩,
  ⟨1,[],digits "2002122012212002020202121212"⟩,
  ⟨3,[(14,digits "2212012122012212012122001212020012200212")],digits "2120122121212121212"⟩]

theorem release (b d : Bool) :
    Trio.Panel (pattern (branch b d)) (prolonged (!(enabled b d))) (tape finish) 348 20 := by
  cases b <;> cases d
  · exact verify (ts:=finish) (gs:=back2) (by decide +kernel)
  · exact verify (ts:=finish) (gs:=back2) (by decide +kernel)
  · exact verify (ts:=finish) (gs:=back3) (by decide +kernel)
  · exact verify (ts:=finish) (gs:=back4) (by decide +kernel)

def record (d : Bool) := latch++(word++(gate d++finish))

theorem size (d : Bool) : span (record d)=1092 := by
  cases d <;> rfl

theorem fold (b d : Bool) :
    Trio.Panel (pattern (label (!b))) (prolonged (!(nextBit b d)))
      (fun s => tape (gate d) (tape finish s)) 612 36 :=
  (select (!b) d).follow (release (!b) d)

theorem period (b d : Bool) :
    Trio.Panel (prolonged (!b)) (prolonged (!(nextBit b d)))
      (tape (record d)) 1092 64 := by
  have e : tape (record d)=fun s => tape latch (block (tape (gate d) (tape finish s))) := by
    funext s
    rw [record,tape_append,tape_append,tape_append]
    rfl
  rw [e]
  exact (launch b).follow ((SixPulse.full b).follow (fold b d))

end Nor

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
