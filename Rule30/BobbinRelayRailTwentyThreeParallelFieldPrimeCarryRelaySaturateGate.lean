import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateCharge

/-!
Choose either truth table polarity without changing the 336-ray width or the 240-tick release time. Both choices restore the extended Bobbin control marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

def emit (d : Bool) : List Tile :=
  if d then [0,0,0,0,3,0,1,2,0,0,2,0,2,1,2] else [0,2,0,1,0,0,0,0,1,0,0,0,2,0,2,1,2]

private def gate0 : List Hop := [
  ⟨1,[],digits "202121212"⟩,
  ⟨1,[],digits "12202122"⟩,
  ⟨0,[],digits "2002122000202020212"⟩,
  ⟨1,[],digits "20020201222121220002"⟩,
  ⟨3,[(14,digits "2212012122012202120122201220122"),(14,digits "121212020200121212020200122020202020212122")],digits "12221200212202122"⟩,
  ⟨0,[],digits "20021220002020202121221200"⟩,
  ⟨1,[],digits "20021220002020122212121212"⟩,
  ⟨2,[(14,digits "221201212201221200202020202120021212")],digits "2002020012120001220122212"⟩,
  ⟨1,[],digits "20212121220002020202020"⟩,
  ⟨1,[],digits "12202122120021220202"⟩,
  ⟨1,[(14,digits "221201212120202021201221200212")],digits "20021220002122120021221201222"⟩,
  ⟨1,[],digits "2002020122002122121212200212"⟩,
  ⟨2,[(14,digits "221201212201220212012120200212002120200")],digits "2001220122012212120020201220"⟩,
  ⟨1,[],digits "2002122012212002020202121212221212"⟩,
  ⟨3,[(14,digits "221201212201221201212200121202001220021221212")],digits "2120122121212121212"⟩]

private def invert0 : List Hop := [
  ⟨1,[],digits "202121212"⟩,
  ⟨2,[(14,digits "221201212201222220212")],digits "2002121212"⟩,
  ⟨1,[],digits "200202020"⟩,
  ⟨1,[],digits "200202000202"⟩,
  ⟨1,[],digits "2021212201220"⟩,
  ⟨1,[],digits "122000202020"⟩,
  ⟨0,[],digits "2002122000202012221212"⟩,
  ⟨1,[],digits "20020201222121222012"⟩,
  ⟨1,[],digits "20020200012202002020202"⟩,
  ⟨1,[],digits "202121212120200212002"⟩,
  ⟨1,[],digits "12202122121212200"⟩,
  ⟨0,[],digits "20021220002020202122002120"⟩,
  ⟨2,[(14,digits "2212012122012212002020202020201222020012")],digits "200202001212000122012202120"⟩,
  ⟨1,[],digits "20212121220002020212121212"⟩,
  ⟨2,[(14,digits "2212012122012222202120122020202020212")],digits "2002121212220212122001220"⟩,
  ⟨1,[],digits "200212200122012202021212122"⟩,
  ⟨2,[(14,digits "221201212201221200212212122121212121212")],digits "200202000202"⟩]

private def gate1 : List Hop := [
  ⟨1,[],digits "20020201222"⟩,
  ⟨1,[],digits "202121212"⟩,
  ⟨1,[],digits "12202122"⟩,
  ⟨0,[],digits "2002122000202020212"⟩,
  ⟨3,[(14,digits "2212012122012212002020202020201222"),(14,digits "1212120202001212120202001212012201212220202")],digits "2001220202021212212"⟩,
  ⟨1,[],digits "2002020202122202"⟩,
  ⟨1,[],digits "20020200020212212"⟩,
  ⟨2,[(14,digits "22120121220122021201212002020")],digits "2001220122012121212"⟩,
  ⟨1,[],digits "2001212020202020"⟩,
  ⟨1,[],digits "2020202020012120"⟩,
  ⟨2,[(14,digits "22120121220122212122202122012")],digits "2001212120020201220"⟩,
  ⟨1,[],digits "2020202020202020"⟩,
  ⟨2,[(14,digits "2212012122012221212222021212")],digits "200121212002020"⟩,
  ⟨1,[],digits "2002122121221200"⟩,
  ⟨2,[(14,digits "22120121220122120021221212")],digits "200202000202"⟩]

private def invert1 : List Hop := [
  ⟨1,[],digits "20020201222"⟩,
  ⟨2,[(14,digits "2212012122012202120122")],digits "2001220122012"⟩,
  ⟨1,[],digits "200121202020"⟩,
  ⟨1,[],digits "200212212001212"⟩,
  ⟨1,[],digits "20020200212212"⟩,
  ⟨1,[],digits "202121222021212"⟩,
  ⟨1,[],digits "1220021212212"⟩,
  ⟨0,[],digits "2002122000202012200212212"⟩,
  ⟨1,[],digits "20021220002020122212122000"⟩,
  ⟨1,[],digits "20020201222121222012121212"⟩,
  ⟨1,[],digits "20212121220121202002020"⟩,
  ⟨1,[],digits "122021221200202021220"⟩,
  ⟨1,[(14,digits "221201212120202021201221212212002")],digits "20021220002122120021221200212212002122"⟩,
  ⟨1,[],digits "2002020122002122121212202021212221212"⟩,
  ⟨2,[(14,digits "22120121220122021201212020021200212121222020212")],digits "200122012201221212002020122021212"⟩,
  ⟨1,[],digits "200212201221200202020212121222121200"⟩,
  ⟨3,[(14,digits "221201212201221201212200121202001220021221212020")],digits "2120122121212121212"⟩]

theorem emit_size (d : Bool) : span (emit d)=336 := by cases d <;> rfl

theorem polarity (b d : Bool) :
    Trio.Panel (register b) (prolonged (b ^^ d)) (tape (emit d)) 336 (19+b.toNat) := by
  cases b <;> cases d
  · exact verify (ts:=emit false) (gs:=invert0) (by decide +kernel)
  · exact verify (ts:=emit true) (gs:=gate0) (by decide +kernel)
  · exact verify (ts:=emit false) (gs:=invert1) (by decide +kernel)
  exact verify (ts:=emit true) (gs:=gate1) (by decide +kernel)


theorem equalize (hn : 2≤n) (h : Running x n b.toNat (!b))
    (l : drop x n=Cascade.hold j (tape (emit d) s)) :
    Cascade.Signal (steps x 240) (n+336) (j+20) (b ^^ d) s := by
  have p : drop (steps x (12*b.toNat)) n=
      tape (emit d) (Cascade.hold (j+b.toNat) s) := by
    rw [Repeat.before,show trace _ _ _=stack _ from h.pulses,l,←Cascade.hold,Cascade.total,Cascade.hold,Weight.waiting,Cascade.hold]
  have q := polarity (!b) d
  rw [show ((!b) ^^ d)=(!(b ^^ d)) by cases b <;> cases d <;> rfl] at q
  obtain ⟨g,w⟩ := q.issue hn h.mark p
  rw [show 240=12*b.toNat+12*(19+(!b).toNat) by cases b <;> rfl,steps_add]
  refine ⟨w,?_⟩
  rw [Repeat.before,show trace _ _ _=stack _ from g,q.after p,←Cascade.hold,Cascade.total,
      Nat.add_assoc j,show b.toNat+(19+(!b).toNat)=20 by cases b <;> rfl]

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
