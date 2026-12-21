import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagReserve

/-!
Two equal-gain adapters. Seven A tiles load the five-state control
into an arithmetic register. The 204-ray exit restores the extended
control marker, including the case requiring nineteen trits.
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

namespace Motion

def forward : List Tile := [0,0,0,0,0,0,0]
def back : List Tile := [0,0,2,1,1,0,2,1,2]
def entry := latch++forward

private def put0 : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨1,[],digits "200212200212212"⟩,
  ⟨1,[],digits "200202000202"⟩,
  ⟨1,[],digits "2021212201220"⟩,
  ⟨1,[],digits "122000202020"⟩,
  ⟨0,[],digits "2002122000202012221212"⟩,
  ⟨1,[],digits "20020201222"⟩]

private def put1 : List Hop := [
  ⟨1,[],digits "2021212201220"⟩,
  ⟨1,[],digits "122000202020"⟩,
  ⟨0,[],digits "2002122000202012221212"⟩,
  ⟨1,[],digits "20020201222121222012"⟩,
  ⟨1,[],digits "202121212201212020"⟩,
  ⟨1,[],digits "1220212212002020"⟩,
  ⟨0,[],digits "200212200020"⟩]

private def get0 : List Hop := [
  ⟨1,[],digits "202121212"⟩,
  ⟨1,[],digits "12202122"⟩,
  ⟨1,[(14,digits "22120121212020202120")],digits "200212200021221200212212"⟩,
  ⟨1,[],digits "20021220002122120121202020122"⟩,
  ⟨1,[],digits "20021220002122120121212121212"⟩,
  ⟨1,[],digits "20020201220021221200202002"⟩,
  ⟨2,[(14,digits "221201212201220212012120200212002121212")],digits "200122012201221212002020122"⟩,
  ⟨1,[],digits "2002122012212002020202121212221212"⟩,
  ⟨3,[(14,digits "221201212201221201212200121202001220021221212")],digits "2120122121212121212"⟩]

private def get1 : List Hop := [
  ⟨1,[],digits "20020201222"⟩,
  ⟨1,[],digits "202121212"⟩,
  ⟨2,[(14,digits "221201212201222220212")],digits "2002121212"⟩,
  ⟨1,[],digits "2002122001220"⟩,
  ⟨1,[],digits "2002122001220"⟩,
  ⟨1,[],digits "20020200212"⟩,
  ⟨2,[(14,digits "221201212201220212121212")],digits "200122020212"⟩,
  ⟨1,[],digits "2002122001220122"⟩,
  ⟨2,[(14,digits "221201212201221200212212122")],digits "200202000202"⟩]

theorem put (b : Bool) :
    Trio.Panel (pattern (label b)) (register b) (tape forward) 98 5 := by
  cases b
  · exact verify (ts:=forward) (gs:=put0) (by decide +kernel)
  exact verify (ts:=forward) (gs:=put1) (by decide +kernel)

theorem restore (b : Bool) :
    Trio.Panel (register b) (prolonged (!b)) (tape back) 204 12 := by
  cases b
  · exact verify (ts:=back) (gs:=get0) (by decide +kernel)
  exact verify (ts:=back) (gs:=get1) (by decide +kernel)

theorem beginStep (b : Bool) :
    Trio.Panel (prolonged (!b)) (register b) (tape entry) 338 19 := by
  have e : tape entry=fun s => tape latch (tape forward s) := by
    funext s
    rw [entry,tape_append]
  rw [e]
  exact (Command.launch b).follow (put b)

/-- A stable suffix can be appended directly, with no reverse preparation. -/
theorem pass {v z : Trace} {w : Tape → Tape} (p : Trio.Panel v z w m k)
    (hn : 2≤n) (a : Distance x n i) (g : Mark (steps x (12*i)) n v)
    (l : drop x n=w s) (f : ∀r,fillTrace (stack r) s=s) :
    Distance (steps x (12*k)) (n+m) i ∧ Mark (steps (steps x (12*k)) (12*i)) (n+m) z ∧
      drop (steps x (12*k)) (n+m)=s := by
  have e : reserve k s=s := (congrArg (reserve k) (f k).symm).trans (Repeat.unpacked _ _)
  exact Weight.Six.carry p hn a g (l.trans (congrArg w e.symm))

end Motion

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
