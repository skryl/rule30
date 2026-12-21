import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryStock

/-!
A single independent bit d can inhibit the command enabled by b.
The front adds an extra pulse exactly when b is set and d is clear.
The rear returns a three-way label at the same time in all cases.
The last 240 rays toggle b and restore the extended input marker.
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

def enabled (b d : Bool) := b && !d

def branch (b d : Bool) : Fin 5 := if b then (if d then 4 else 3) else 2

def fork (b d : Bool) := digits (if b then
    (if d then "20012201220122002120202" else "212012121212") else "21201221212")

def front (d : Bool) : List Tile := 2::(Switch.bit (!d)++[0,1,2,1,2])
def rear : List Tile := [1,1,2]
def gate (d : Bool) := front d++rear

private def front00 : List Hop := [
  ⟨2,[(14,digits "2212012122012122")],digits "1222"⟩,
  ⟨0,[],digits "20021220002020"⟩,
  ⟨1,[],digits "200212200020201222"⟩,
  ⟨1,[],digits "2002020122212122"⟩,
  ⟨1,[],digits "2002020001220200202"⟩,
  ⟨2,[(14,digits "2212012122012202120122120122020")],digits "2001220122012201220"⟩,
  ⟨1,[],digits "200212201221200212212"⟩,
  ⟨3,[(14,digits "2212012122012212012122001212020012")],digits "21201221212"⟩]

private def rear2 : List Hop := [
  ⟨1,[],digits "2001220122012"⟩,
  ⟨1,[],digits "2002122012212002"⟩,
  ⟨3,[(14,digits "22120121220122120121220012120")],digits "212012"⟩]

private def front01 : List Hop := [
  ⟨2,[(14,digits "2212012122012122")],digits "1222"⟩,
  ⟨1,[(14,digits "22120121212020")],digits "2002122000212212"⟩,
  ⟨1,[],digits "2002020122002122"⟩,
  ⟨1,[],digits "20020200012121220"⟩,
  ⟨2,[(14,digits "2212012122012202120122201220")],digits "20012201220122002120"⟩,
  ⟨1,[],digits "2002122012212002020202"⟩,
  ⟨3,[(14,digits "2212012122012212012122001212020012")],digits "21201221212"⟩]

private def front10 : List Hop := [
  ⟨2,[(14,digits "2212012122012202120121200")],digits "2001220122012"⟩,
  ⟨1,[],digits "200121202020"⟩,
  ⟨1,[],digits "200212212001212"⟩,
  ⟨1,[],digits "20020200212212"⟩,
  ⟨1,[],digits "200202001212020012"⟩,
  ⟨2,[(14,digits "2212012122012202121222021201212")],digits "200122012201222012212"⟩,
  ⟨1,[],digits "20021220122120021201212"⟩,
  ⟨3,[(14,digits "221201212201221201212200121200202")],digits "212012121212"⟩]

private def rear3 : List Hop := [
  ⟨1,[],digits "200122020212012"⟩,
  ⟨1,[],digits "2002122001220122"⟩,
  ⟨2,[(14,digits "221201212201221200212212122")],digits "200202000202"⟩]

private def front11 : List Hop := [
  ⟨2,[(14,digits "2212012122012202120121200")],digits "2001220122012"⟩,
  ⟨2,[(14,digits "22120121220122120000121212")],digits "20020200212200"⟩,
  ⟨1,[],digits "202121222021212"⟩,
  ⟨1,[],digits "20021221212121200"⟩,
  ⟨2,[(14,digits "22120121220122120021221212212")],digits "200202000202122222"⟩,
  ⟨1,[],digits "2002020001212120121212"⟩,
  ⟨2,[(14,digits "2212012122012202120122201220121212")],digits "20012201220122002120202"⟩]

private def rear4 : List Hop := [
  ⟨1,[],digits "2002122012212002020202120"⟩,
  ⟨2,[],digits "202121220122020"⟩,
  ⟨2,[(14,digits "22120121220122221200001212")],digits "20020200212"⟩]

private def back4 : List Hop := [
  ⟨1,[],digits "202121222"⟩,
  ⟨1,[],digits "12200"⟩,
  ⟨0,[],digits "20021220002020"⟩,
  ⟨2,[(14,digits "221201212201221200202020202")],digits "200202001212000"⟩,
  ⟨1,[],digits "202121212200"⟩,
  ⟨1,[],digits "1220212212"⟩,
  ⟨1,[(14,digits "2212012121202020212012")],digits "2002122000212212002122120"⟩,
  ⟨1,[],digits "200202012200212212121220"⟩,
  ⟨2,[(14,digits "22120121220122021201212020021200212")],digits "200122012201221212002020"⟩,
  ⟨1,[],digits "2002122012212002020202121212"⟩,
  ⟨3,[(14,digits "2212012122012212012122001212020012200212")],digits "2120122121212121212"⟩]

theorem signal (b d : Bool) :
    Trio.Panel (pattern (label b)) (fork b d) (tape (front d)) 190
      (11+(enabled b d).toNat) := by
  cases b <;> cases d
  · exact verify (ts:=front false) (gs:=front00) (by decide +kernel)
  · exact verify (ts:=front true) (gs:=front01) (by decide +kernel)
  · exact verify (ts:=front false) (gs:=front10) (by decide +kernel)
  · exact verify (ts:=front true) (gs:=front11) (by decide +kernel)

theorem restore (b d : Bool) :
    Trio.Panel (fork b d) (pattern (branch b d)) (tape rear) 74
      (5-(enabled b d).toNat) := by
  cases b <;> cases d
  · exact verify (ts:=rear) (gs:=rear2) (by decide +kernel)
  · exact verify (ts:=rear) (gs:=rear2) (by decide +kernel)
  · exact verify (ts:=rear) (gs:=rear3) (by decide +kernel)
  · exact verify (ts:=rear) (gs:=rear4) (by decide +kernel)

theorem select (b d : Bool) :
    Trio.Panel (pattern (label b)) (pattern (branch b d)) (tape (gate d)) 264 16 := by
  have a := (signal b d).follow (restore b d)
  have h : 11+(enabled b d).toNat+(5-(enabled b d).toNat)=16 := by
    cases enabled b d <;> rfl
  have e : tape (gate d)=fun s => tape (front d) (tape rear s) := by
    funext s
    exact tape_append _ _ _
  rw [h] at a
  rw [e]
  exact a

theorem toggle (b d : Bool) :
    Trio.Panel (pattern (branch b d)) (prolonged b) block 240 14 := by
  cases b <;> cases d
  · exact reach false
  · exact reach false
  · exact reach true
  · exact verify (ts:=word) (gs:=back4) (by decide +kernel)

theorem size (d : Bool) : span (gate d)=264 := by cases d <;> rfl

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
