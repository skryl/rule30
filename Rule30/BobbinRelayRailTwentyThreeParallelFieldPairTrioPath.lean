import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioEdges

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Six transitions on three physical labels in each of two modes.
The 212-ray mode emits twelve pulses. The 260-ray mode emits
fourteen plus an extra pulse when the destination differs
from label one.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

private theorem p0 : Panel (digits "20020201222") (digits "200122012201") (Write.load true) 34 2 := by
  apply double (t:=digits "22120121220122021201") (j:=14) (l:=16) (by decide)
  decide +kernel

private theorem p1 : Panel (digits "200122012201") (digits "200212201221") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p2 : Panel (digits "200212201221") (digits "200212200") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p3 : Panel (digits "200212200") (digits "200212200") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p4 : Panel (digits "200212200") (digits "20020") (Write.load true) 34 2 := by
  apply double (t:=digits "221201212201221200") (j:=14) (l:=16) (by decide)
  decide +kernel

private theorem p5 : Panel (digits "20020") (digits "20020200") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p6 : Panel (digits "20020200") (digits "202121") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p7 : Panel (digits "202121") (digits "1220") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p8 : Panel (digits "1220") (digits "200212200020") (prefixTape [false]) 14 0 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p9 : Panel (digits "200212200020") (digits "20020201222") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p10 : Panel (digits "20020201222") (digits "202121212") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p11 : Panel (digits "200212200020") (digits "200202001") (Write.load true) 34 2 := by
  apply double (t:=digits "22120121220122120020") (j:=14) (l:=16) (by decide)
  decide +kernel

private theorem p12 : Panel (digits "200202001") (digits "200202001220") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p13 : Panel (digits "200202001220") (digits "2021212121") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p14 : Panel (digits "2021212121") (digits "200212221201") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p15 : Panel (digits "200212221201") (digits "2002122001") (Write.load true) 34 2 := by
  apply double (t:=digits "22120121220122120121221") (j:=14) (l:=16) (by decide)
  decide +kernel

private theorem p16 : Panel (digits "2002122001") (digits "2002122001") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p17 : Panel (digits "2002122001") (digits "20020200") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p18 : Panel (digits "202121212") (digits "200212121") (Write.load true) 34 2 := by
  apply double (t:=digits "22120121220122222021") (j:=14) (l:=16) (by decide)
  decide +kernel

private theorem p19 : Panel (digits "200212121") (digits "2002122001") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p20 : Panel (digits "2002122001") (digits "2002020021") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p21 : Panel (digits "2002020021") (digits "20020200121") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p22 : Panel (digits "20020200121") (digits "200122012201") (Write.load true) 34 2 := by
  apply double (t:=digits "2212012122012202121222") (j:=14) (l:=16) (by decide)
  decide +kernel

private theorem p23 : Panel (digits "200212201221") (digits "2002122002") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p24 : Panel (digits "2002122002") (digits "20020200") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p25 : Panel (digits "20020201222") (digits "20212121") (Write.load false) 34 2 := by
  apply double (t:=digits "2002122012202002020001") (j:=18) (l:=12) (by decide)
  decide +kernel

private theorem p26 : Panel (digits "20212121") (digits "20021222120") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p27 : Panel (digits "20021222120") (digits "200202020") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p28 : Panel (digits "200202020") (digits "200202000") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p29 : Panel (digits "200202000") (digits "200122012201") (Write.load true) 34 2 := by
  apply double (t:=digits "22120121220122021201") (j:=14) (l:=16) (by decide)
  decide +kernel

private theorem p30 : Panel (digits "200212200020") (digits "20020201222") (Write.load false) 34 2 := by
  apply double (t:=digits "200212201220200212200020") (j:=18) (l:=12) (by decide)
  decide +kernel

private theorem p31 : Panel (digits "20020201222") (digits "2002020001220") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p32 : Panel (digits "2002020001220") (digits "2021212121") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p33 : Panel (digits "202121212") (digits "200202020") (Write.load false) 34 2 := by
  apply double (t:=digits "20021220122020021222120") (j:=18) (l:=12) (by decide)
  decide +kernel

private theorem p34 : Panel (digits "200202020") (digits "2002020002") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p35 : Panel (digits "2002020002") (digits "20212122") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p36 : Panel (digits "20212122") (digits "20021221") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p37 : Panel (digits "20021221") (digits "20020") (Write.load true) 34 2 := by
  apply double (t:=digits "221201212201221200") (j:=14) (l:=16) (by decide)
  decide +kernel

theorem route (b : Bool) (a : Mode) : Panel (token a) (token (change b a)) (load b) 212 12 := by
  have z : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀i : Mode,i=0 ∨ i=1 ∨ i=2) a
  cases b <;> rcases z with rfl|rfl|rfl
  · exact p0.follow (p1.follow (p2.follow (p3.follow (p4.follow (p5.follow (p6.follow (p7.follow (p8.follow (p9.follow (p10))))))))))
  · exact p11.follow (p12.follow (p13.follow (p14.follow (p15.follow (p16.follow (p17.follow (p6.follow (p7.follow (p8.follow (p9))))))))))
  · exact p18.follow (p19.follow (p20.follow (p21.follow (p22.follow (p1.follow (p23.follow (p24.follow (p6.follow (p7.follow (p8))))))))))
  · exact p25.follow (p26.follow (p27.follow (p28.follow (p29.follow (p1.follow (p23.follow (p24.follow (p6.follow (p7.follow (p8))))))))))
  · exact p30.follow (p31.follow (p32.follow (p14.follow (p15.follow (p16.follow (p17.follow (p6.follow (p7.follow (p8.follow (p9))))))))))
  · exact p33.follow (p34.follow (p35.follow (p36.follow (p37.follow (p5.follow (p6.follow (p7.follow (p8.follow (p9.follow (p10))))))))))

private theorem p38 : Panel (digits "1220") (digits "1222") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p39 : Panel (digits "1222") (digits "20021220002") (prefixTape [false]) 14 0 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p40 : Panel (digits "20021220002") (digits "20020201") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p41 : Panel (digits "20020201") (digits "202121") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p42 : Panel (digits "2002020021") (digits "20212122") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p43 : Panel (digits "20212122") (digits "2002122121") (prefixTape [true]) 20 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p44 : Panel (digits "2002122121") (digits "20020200") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

private theorem p45 : Panel (digits "200212200") (digits "20020") (prefixTape [false]) 14 1 := by
  apply plain
  apply Field.single
  decide +kernel

def counted (b : Bool) (s : Tape) := Write.load (!b) (prefixTape (parse "101")
  (Write.load true (prefixTape (parse "100100000") s)))

def price (a : Mode) := (decide (a≠1)).toNat

theorem countRoute (b : Bool) (a : Mode) :
    Panel (token a) (token (change (!b) a)) (counted b) 260
      (14+price (change (!b) a)) := by
  have z : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀i : Mode,i=0 ∨ i=1 ∨ i=2) a
  cases b <;> rcases z with rfl|rfl|rfl
  · exact p0.follow (p1.follow (p2.follow (p3.follow (p4.follow (p5.follow (p6.follow (p7.follow (p38.follow (p39.follow (p40.follow (p41.follow (p7.follow (p8)))))))))))))
  · exact p11.follow (p12.follow (p13.follow (p14.follow (p15.follow (p16.follow (p20.follow (p42.follow (p43.follow (p44.follow (p6.follow (p7.follow (p8.follow (p9)))))))))))))
  · exact p18.follow (p19.follow (p20.follow (p21.follow (p22.follow (p1.follow (p2.follow (p45.follow (p5.follow (p6.follow (p7.follow (p8.follow (p9.follow (p10)))))))))))))
  · exact p25.follow (p26.follow (p27.follow (p28.follow (p29.follow (p1.follow (p2.follow (p45.follow (p5.follow (p6.follow (p7.follow (p8.follow (p9.follow (p10)))))))))))))
  · exact p30.follow (p31.follow (p32.follow (p14.follow (p15.follow (p16.follow (p20.follow (p42.follow (p43.follow (p44.follow (p6.follow (p7.follow (p8.follow (p9)))))))))))))
  · exact p33.follow (p34.follow (p35.follow (p36.follow (p37.follow (p5.follow (p6.follow (p7.follow (p38.follow (p39.follow (p40.follow (p41.follow (p7.follow (p8)))))))))))))

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
