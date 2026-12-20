import Rule30.BobbinRelayRailTwentyThreeParallelFieldPair

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Finite certificates for the short common bridges. Each segment accepts every legal continuation at the incoming trace.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Link

private theorem step0 : Works (digits "22012201212") (digits "2012202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step1 : Works (digits "2012202") (digits "202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step2 : Works (digits "22012200121200") (digits "201220002") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step3 : Works (digits "201220002") (digits "2012202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step4 : Works (digits "2222212122") (digits "202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step5 : Works (digits "2202121212") (digits "1222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step6 : Works (digits "220122120200") (digits "201220002") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step7 : Works (digits "2202121212221212") (digits "1222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step8 : Works (digits "220012120") (digits "20020202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step9 : Works (digits "2121212120") (digits "202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step10 : Works (digits "201220202020") (digits "202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step11 : Works (digits "20122001220122") (digits "2012202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step12 : Works (digits "202001212020") (digits "202012201") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step13 : Works (digits "202012201") (digits "20020202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step14 : Works (digits "21200212") (digits "200212201221201") [false] 0 := by
  apply Field.single;decide +kernel

private theorem step15 : Works (digits "200212201221201") (digits "20021220021220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step16 : Works (digits "20021220021220") (digits "200202001") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step17 : Works (digits "200202001") (digits "20212121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step18 : Works (digits "2020020212212") (digits "2012201220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step19 : Works (digits "2012201220") (digits "2012202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step20 : Works (digits "2020202001220") (digits "1222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step21 : Works (digits "20012121212") (digits "2020202") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step22 : Works (digits "2020202") (digits "1222") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step23 : Works (digits "2122001220") (digits "1220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step24 : Works (digits "2020001212002") (digits "2012201220") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step25 : Works (digits "2020000212212121212") (digits "2012200002") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step26 : Works (digits "2012200002") (digits "201220002") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step27 : Works (digits "21212012121212") (digits "21222121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step28 : Works (digits "21222121") (digits "202121") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step29 : Works (digits "212120021221200212") (digits "21221") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step30 : Works (digits "21221") (digits "1212") [false] 1 := by
  apply Field.single;decide +kernel

private theorem step31 : Works (digits "1212") (digits "200212200020") [false] 0 := by
  apply Field.single;decide +kernel


theorem Gate.path (a : Gate) (p : Bits) :
    Works (a.middle p) (label (a.update p)) bridge 4 := by
  obtain ⟨b,h⟩ := p
  intro x s n
  cases a <;> cases b <;> cases h
  · exact step0.follow (step1.follow (Link.e35.follow (Link.e2.follow Link.e26)))
  · exact step2.follow (step3.follow (step1.follow (Link.e35.follow Link.e2)))
  · exact step4.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17)))
  · exact step5.follow (Link.e6.follow (Link.e26.follow (Link.e16.follow Link.e37)))
  · exact step6.follow (step3.follow (step1.follow (Link.e35.follow Link.e2)))
  · exact step7.follow (Link.e6.follow (Link.e26.follow (Link.e16.follow Link.e37)))
  · exact step8.follow (Link.e19.follow (Link.e39.follow (Link.e6.follow Link.e26)))
  · exact step9.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17)))
  · exact step10.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17)))
  · exact step11.follow (step1.follow (Link.e35.follow (Link.e2.follow Link.e26)))
  · exact step12.follow (step13.follow (Link.e19.follow (Link.e39.follow Link.e6)))
  · exact step14.follow (step15.follow (step16.follow (step17.follow Link.e37)))
  · exact step18.follow (step19.follow (step1.follow (Link.e35.follow Link.e2)))
  · exact step20.follow (Link.e6.follow (Link.e26.follow (Link.e16.follow Link.e37)))
  · exact step21.follow (step22.follow (Link.e6.follow (Link.e26.follow Link.e17)))
  · exact step23.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow Link.e37)))

theorem bootPath (p : Bits) : Works (bootMiddle p) (label p) bootBridge 5 := by
  obtain ⟨b,h⟩ := p
  intro x s n
  cases b <;> cases h
  · exact step24.follow (step19.follow (step1.follow (Link.e35.follow (Link.e2.follow Link.e26))))
  · exact step25.follow (step26.follow (step3.follow (step1.follow (Link.e35.follow Link.e2))))
  · exact step27.follow (step28.follow (Link.e35.follow (Link.e2.follow (Link.e26.follow Link.e17))))
  · exact step29.follow (step30.follow (step31.follow (Link.e26.follow (Link.e16.follow Link.e37))))

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
