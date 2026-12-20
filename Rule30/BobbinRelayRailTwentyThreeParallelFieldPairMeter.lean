import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairStock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Nine primitive words preserve the four-state boundary. The last two
constructors group runs of the first primitive to shorten program encodings.
-/

namespace Field.Pair.Meter
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Link

inductive Part where
  | u0 | u1 | u2 | u3 | u4 | u5 | u6 | u7 | u8 | four | eight
  deriving DecidableEq, Repr

def Part.word : Part → List Bool
  | .u0 => parse "0"
  | .u1 => parse "00011000000"
  | .u2 => parse "010011000000"
  | .u3 => parse "000110011000000"
  | .u4 => parse "0001100011000000"
  | .u5 => parse "0001110011000000"
  | .u6 => parse "00011110011000000"
  | .u7 => parse "01001100011000000"
  | .u8 => parse "000111110011000000"
  | .four => parse "0000"
  | .eight => parse "00000000"

def Part.rays : Part → Nat
  | .u0 => 14
  | .u1 => 166
  | .u2 => 186
  | .u3 => 234
  | .u4 => 248
  | .u5 => 254
  | .u6 => 274
  | .u7 => 268
  | .u8 => 294
  | .four => 56
  | .eight => 112

def spin (cw : Bool) (p : Bits) : Bits :=
  if cw then (p.2,!p.1) else (!p.2,p.1)

def Part.move : Part → Table
  | .u0 => spin false
  | .u1 => spin false
  | .u2 => spin false
  | .u3 => spin true
  | .u4 => id
  | .u5 => spin true
  | .u6 => spin true
  | .u7 => id
  | .u8 => spin true
  | .four => id
  | .eight => id

def Part.gain : Part → Bits → Nat
  | .u0,(false, false) => 1
  | .u0,(false, true) => 1
  | .u0,(true, false) => 1
  | .u0,(true, true) => 0
  | .u1,_ => 9
  | .u2,(false, false) => 11
  | .u2,(false, true) => 10
  | .u2,(true, false) => 10
  | .u2,(true, true) => 10
  | .u3,(false, false) => 13
  | .u3,(false, true) => 13
  | .u3,(true, false) => 12
  | .u3,(true, true) => 13
  | .u4,(false, false) => 13
  | .u4,(false, true) => 14
  | .u4,(true, false) => 13
  | .u4,(true, true) => 14
  | .u5,(false, false) => 14
  | .u5,(false, true) => 14
  | .u5,(true, false) => 13
  | .u5,(true, true) => 15
  | .u6,(false, false) => 15
  | .u6,(false, true) => 15
  | .u6,(true, false) => 14
  | .u6,(true, true) => 16
  | .u7,(false, false) => 15
  | .u7,(false, true) => 15
  | .u7,(true, false) => 14
  | .u7,(true, true) => 15
  | .u8,(false, false) => 16
  | .u8,(false, true) => 16
  | .u8,(true, false) => 15
  | .u8,(true, true) => 17
  | .four,_ => 3
  | .eight,_ => 6

theorem Part.shape (a : Part) : width a.word=a.rays := by
  cases a <;> decide +kernel

private theorem step0 : Works (digits "202121212") (digits "12202122") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step1 : Works (digits "12202122") (digits "200212200020202021") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem step2 : Works (digits "200212200020202021") (digits "2002020122212122000") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step3 : Works (digits "2002020122212122000") (digits "202121212201220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step4 : Works (digits "202121212201220") (digits "2002122212012202") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step5 : Works (digits "2002122212012202") (digits "2120") [true] 2 := by
  apply Field.single
  decide +kernel

private theorem step6 : Works (digits "200212200020") (digits "20020") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step7 : Works (digits "1222") (digits "200212200") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem step8 : Works (digits "12202122") (digits "2002122000202020") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem step9 : Works (digits "20021220002020") (digits "200212200020201222") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step10 : Works (digits "200212200020201222") (digits "2002122000202012220") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step11 : Works (digits "2002122000202012220") (digits "20020201222121222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step12 : Works (digits "2002122002") (digits "2002122001") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step13 : Works (digits "2002122001") (digits "2002122001") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step14 : Works (digits "20212121") (digits "122021") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step15 : Works (digits "122021") (digits "1222121") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step16 : Works (digits "1222121") (digits "122212122") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step17 : Works (digits "122212122") (digits "20021220002020201220") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem step18 : Works (digits "20021220002020201220") (digits "200202012221212201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step19 : Works (digits "200202012221212201") (digits "20212121220121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step20 : Works (digits "200212201221") (digits "200212200") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step21 : Works (digits "200212200020") (digits "20021220002020") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step22 : Works (digits "200212200020202021") (digits "20020201222121220002") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step23 : Works (digits "20020201222121220002") (digits "20212121220122000") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step24 : Works (digits "20212121220122000") (digits "200212221201220202") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step25 : Works (digits "200212200020") (digits "200212200020") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step26 : Works (digits "2120121") (digits "20012202") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step27 : Works (digits "20012202") (digits "2002122001") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step28 : Works (digits "2002122001") (digits "2002020021") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step29 : Works (digits "2002020021") (digits "20212122") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem step30 : Works (digits "20212122") (digits "2002122121") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step31 : Works (digits "2002122121") (digits "2002122001") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem step32 : Works (digits "12202122") (digits "20021220002") [false] 0 := by
  apply Field.single
  decide +kernel


theorem Part.correct (a : Part) (p : Bits) :
    Works (label p) (label (a.move p)) a.word (a.gain p) := by
  obtain ⟨b,h⟩ := p
  intro x s n
  cases a <;> cases b <;> cases h
  · exact Link.e17
  · exact Link.e26
  · exact step0
  · exact Link.e4
  · exact Link.e15.follow (Link.e35.follow (Link.e1.follow (Link.e55.follow (Link.e55.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17)))))))))
  · exact Link.e25.follow (Link.e14.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e5.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26)))))))))
  · exact Link.e38.follow (Link.e0.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37)))))))))
  · exact step1.follow (step2.follow (step3.follow (step4.follow (step5.follow (Link.e40.follow (Link.e32.follow (Link.e31.follow (Link.e10.follow (Link.e35.follow Link.e2)))))))))
  · exact Link.e16.follow (Link.e62.follow (Link.e34.follow (Link.e20.follow (Link.e67.follow (Link.e53.follow (Link.e30.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17))))))))))
  · exact step6.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e5.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26))))))))))
  · exact Link.e38.follow (Link.e42.follow (step7.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37))))))))))
  · exact step8.follow (Link.e56.follow (Link.e29.follow (Link.e18.follow (Link.e65.follow (Link.e58.follow (Link.e40.follow (Link.e32.follow (Link.e31.follow (Link.e10.follow (Link.e35.follow Link.e2))))))))))
  · exact Link.e15.follow (Link.e35.follow (Link.e3.follow (step9.follow (step10.follow (step11.follow (Link.e18.follow (Link.e65.follow (Link.e58.follow (Link.e40.follow (Link.e32.follow (Link.e31.follow (Link.e10.follow (Link.e35.follow Link.e2)))))))))))))
  · exact Link.e25.follow (Link.e14.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (step7.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37)))))))))))))
  · exact Link.e38.follow (Link.e0.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e5.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26)))))))))))))
  · exact step1.follow (step2.follow (step3.follow (step4.follow (step5.follow (Link.e40.follow (Link.e32.follow (step12.follow (step13.follow (Link.e30.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17)))))))))))))
  · exact Link.e15.follow (Link.e35.follow (Link.e1.follow (Link.e55.follow (Link.e55.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e5.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26))))))))))))))
  · exact Link.e26.follow (Link.e16.follow (step14.follow (step15.follow (step16.follow (step17.follow (step18.follow (step19.follow (Link.e65.follow (Link.e58.follow (Link.e40.follow (Link.e32.follow (Link.e31.follow (Link.e10.follow (Link.e35.follow Link.e2))))))))))))))
  · exact Link.e38.follow (Link.e0.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e1.follow (Link.e55.follow (Link.e55.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17))))))))))))))
  · exact step1.follow (step2.follow (step3.follow (step4.follow (step5.follow (Link.e40.follow (step20.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37))))))))))))))
  · exact Link.e15.follow (Link.e35.follow (Link.e2.follow (step21.follow (step9.follow (step10.follow (step11.follow (Link.e18.follow (Link.e65.follow (Link.e58.follow (Link.e40.follow (Link.e32.follow (Link.e31.follow (Link.e10.follow (Link.e35.follow Link.e2))))))))))))))
  · exact Link.e25.follow (Link.e14.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e44.follow (step7.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37))))))))))))))
  · exact Link.e38.follow (Link.e0.follow (Link.e23.follow (Link.e45.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e5.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26))))))))))))))
  · exact step1.follow (step22.follow (step23.follow (step24.follow (Link.e60.follow (Link.e68.follow (Link.e9.follow (Link.e20.follow (Link.e67.follow (Link.e53.follow (Link.e30.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17))))))))))))))
  · exact Link.e15.follow (Link.e35.follow (Link.e2.follow (step25.follow (step21.follow (step9.follow (step10.follow (step11.follow (Link.e18.follow (Link.e65.follow (Link.e58.follow (Link.e40.follow (Link.e32.follow (Link.e31.follow (Link.e10.follow (Link.e35.follow Link.e2)))))))))))))))
  · exact Link.e25.follow (Link.e14.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e44.follow (Link.e44.follow (step7.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37)))))))))))))))
  · exact Link.e38.follow (Link.e0.follow (Link.e23.follow (Link.e45.follow (Link.e45.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e5.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26)))))))))))))))
  · exact step1.follow (step22.follow (step23.follow (step24.follow (Link.e60.follow (step26.follow (step27.follow (step28.follow (step29.follow (step30.follow (step31.follow (Link.e30.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17)))))))))))))))
  · exact Link.e16.follow (Link.e62.follow (Link.e34.follow (Link.e20.follow (Link.e67.follow (Link.e53.follow (Link.e30.follow (Link.e10.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e5.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26)))))))))))))))
  · exact Link.e25.follow (Link.e49.follow (Link.e11.follow (step14.follow (step15.follow (step16.follow (step17.follow (step18.follow (step19.follow (Link.e65.follow (Link.e58.follow (Link.e40.follow (Link.e32.follow (Link.e31.follow (Link.e10.follow (Link.e35.follow Link.e2)))))))))))))))
  · exact Link.e38.follow (Link.e42.follow (step7.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e1.follow (Link.e55.follow (Link.e55.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17)))))))))))))))
  · exact step8.follow (Link.e56.follow (Link.e29.follow (Link.e18.follow (Link.e65.follow (Link.e58.follow (Link.e40.follow (step20.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37)))))))))))))))
  · exact Link.e15.follow (Link.e35.follow (Link.e2.follow (step25.follow (step25.follow (step21.follow (step9.follow (step10.follow (step11.follow (Link.e18.follow (Link.e65.follow (Link.e58.follow (Link.e40.follow (Link.e32.follow (Link.e31.follow (Link.e10.follow (Link.e35.follow Link.e2))))))))))))))))
  · exact Link.e25.follow (Link.e14.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e44.follow (Link.e44.follow (Link.e44.follow (step7.follow (Link.e23.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37))))))))))))))))
  · exact Link.e38.follow (Link.e0.follow (Link.e23.follow (Link.e45.follow (Link.e45.follow (Link.e45.follow (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e5.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26))))))))))))))))
  · exact step1.follow (step22.follow (step23.follow (step24.follow (Link.e60.follow (step26.follow (step27.follow (step13.follow (step28.follow (step29.follow (step30.follow (step31.follow (Link.e30.follow (Link.e10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17))))))))))))))))
  · exact Link.e15.follow (Link.e35.follow (Link.e2.follow Link.e26))
  · exact Link.e25.follow (Link.e14.follow (Link.e35.follow Link.e2))
  · exact Link.e38.follow (Link.e2.follow (Link.e26.follow Link.e17))
  · exact Link.e4.follow (Link.e26.follow (Link.e16.follow Link.e37))
  · exact Link.e15.follow (Link.e35.follow (Link.e1.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow Link.e26))))))
  · exact Link.e25.follow (Link.e14.follow (Link.e35.follow (Link.e1.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow Link.e2))))))
  · exact Link.e38.follow (Link.e1.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17))))))
  · exact step32.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37))))))

end Field.Pair.Meter

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
