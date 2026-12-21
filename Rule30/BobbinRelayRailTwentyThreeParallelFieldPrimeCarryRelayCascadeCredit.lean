import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagPins

/-!
Compact unscaled counter at 232 rays for an independent input.
A high pin contributes one extra period. Both branches restore
the five-state label used by the source tally.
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

namespace Cascade.Head
open Flag (amount)

def appendage : List Tile := [0,0,0,0,1,1,0,1,0,1,1]
def credit (b : Bool) : List Tile := 0::(Switch.bit (!b)++appendage)

private def pin0 : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨1,[],digits "200212200212212"⟩,
  ⟨1,[],digits "200212200122012212"⟩,
  ⟨1,[],digits "2002020021220122"⟩,
  ⟨1,[],digits "20212122202122"⟩,
  ⟨1,[],digits "1220021212212"⟩,
  ⟨0,[],digits "2002122000202012200212212"⟩,
  ⟨1,[],digits "20021220002020122212122000"⟩,
  ⟨1,[],digits "200212200020201222020122012"⟩,
  ⟨1,[],digits "2002020122212122221200212"⟩,
  ⟨1,[],digits "20020200012202002020202020"⟩,
  ⟨1,[],digits "202121212120200212002122"⟩,
  ⟨1,[],digits "200212221201220202121221212"⟩,
  ⟨2,[],digits "212012"⟩]

private def pin1 : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨3,[(14,digits "22120121220122120121220012120")],digits "212012"⟩,
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨1,[],digits "200212200212212"⟩,
  ⟨1,[],digits "200202000202"⟩,
  ⟨1,[],digits "2021212201220"⟩,
  ⟨1,[],digits "2002122121212"⟩,
  ⟨1,[],digits "20021220012201220"⟩,
  ⟨1,[],digits "20020200212200"⟩,
  ⟨1,[],digits "200202001212020012"⟩,
  ⟨1,[],digits "2021212122002122"⟩,
  ⟨1,[],digits "2002122212012201220"⟩,
  ⟨2,[],digits "212012"⟩]

theorem size (b : Bool) : span (credit b)=232 := by cases b <;> rfl

theorem add (b : Bool) :
    Trio.Panel (pattern 2) (pattern 2) (tape (credit b)) 232 (13+Flag.digit b) := by
  cases b
  · exact verify (ts:=credit false) (gs:=pin0) (by decide +kernel)
  exact verify (ts:=credit true) (gs:=pin1) (by decide +kernel)

def cards (v : List Bool) := v.flatMap credit

theorem width (v : List Bool) : span (cards v)=232*v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [cards,List.flatMap_cons,←cards,span_append,size,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem issue (v : List Bool) (hn : 2≤n) (h : Weight.State x n i 2)
    (l : drop x n=tape (cards v) s) :
    Weight.State x (n+232*v.length) (i+13*v.length+amount v) 2 ∧
      drop x (n+232*v.length)=s := by
  induction v generalizing n i with
  | nil => exact ⟨h,l⟩
  | cons b v ih =>
    rw [cards,List.flatMap_cons,←cards,tape_append] at l
    have d := (add b).after l
    have q := Weight.cross (add b) hn h l
    have f := ih (by omega) ⟨q.1,q.2⟩ d
    rw [List.length_cons,show amount (b::v)=Flag.digit b+amount v by rfl,
      show n+232*(v.length+1)=n+232+232*v.length by omega,
      show i+13*(v.length+1)+(Flag.digit b+amount v)=
        i+(13+Flag.digit b)+13*v.length+amount v by omega]
    exact f

end Cascade.Head

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
