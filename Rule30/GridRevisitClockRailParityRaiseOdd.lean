import Rule30.GridRevisitClockRailParity

/-!
Both marker branches of the raiseOdd record, checked against arbitrary incoming counts.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

open Proof
namespace RaiseOdd

namespace Odd

def r0 := route 17 0xd8393c6100d6fa64c700303b0841002ff2b0850017c6a4c500d10984c502657de4a502863850a70016c2986100300aa50700d106bc4100d81e64e700d6f9886100ca013105068019248502891384c50288b36465
theorem r0_ok : Forward.inspect (digits "200212002021221") (digits "0202121212")
    r0 (Op.raiseOdd.bits >>> 0) 0 (digits "020212121210212") (digits "012200212")=true := by
  decide +kernel

def r1 := route 17 0x11815e9902722a0c41029d8e1cc50558476cc7078bf4a0410658204485028baf2d07017750c861071872eca7004b48a06100ccd2450707db978c410692a91d0706b148d821079a31e0c7004c0e70210010d22e79
theorem r1_ok : Forward.inspect (digits "021212121021202") (digits "12212001")
    r1 (Op.raiseOdd.bits >>> 107) 81 (digits "200212002021221") (digits "0202121212")=true := by
  decide +kernel

def r2 := route 17 0x756652ca50696bd1ca700d9a5d86102726a610707185ef041079b2d2ca700df88c84100e119ecc7004813206100144cc63900109ad4410047cd04c7001823c0610048085239004814804100196e10c70010e5cc61
theorem r2_ok : Forward.inspect (digits "212102120202121") (digits "122020212012")
    r2 (Op.raiseOdd.bits >>> 250) 185 (digits "021212121021202") (digits "12212001")=true := by
  decide +kernel

def r3 := route 17 0xffd84c7001823c06100481e50a70008581861001822a507001658bc4100190264850007f350c5001806b145004804a50700993bbc4100c9d3e6990696b2746106bc9f2a3907a17c584107a30d60c701c8827061
theorem r3_ok : Forward.inspect (digits "212020212121210") (digits "02002020")
    r3 (Op.raiseOdd.bits >>> 389) 280 (digits "212102120202121") (digits "122020212012")=true := by
  decide +kernel

def r4 := route 17 0x792a230e707a3d7d461068046846500e119e4c7004813086100478eb0a500481e24a70008583c61001822e507001658884100190230850007f324c500180685050018cc64e70018cc086100173c30c70016c2d441
theorem r4_ok : Forward.inspect (digits "210212020212121") (digits "020021201212")
    r4 (Op.raiseOdd.bits >>> 530) 388 (digits "212020212121210") (digits "02002020")=true := by
  decide +kernel

def r5 := route 17 0x9029ecc500ca0161050680194485028913acc507f0a91c65003bf2ee7902865a084100954db0a70029a5d44100407b84a5009022e48500182550c500478eb0a500481e24a700196e3c610031c3e507024b9b0841
theorem r5_ok : Forward.inspect (digits "102120202121212") (digits "2020202020")
    r5 (Op.raiseOdd.bits >>> 637) 469 (digits "210212020212121") (digits "020021201212")=true := by
  decide +kernel

def r6 := route 17 0x4756d27907dbcd804107e9e890a702a34dcc4100bb24de7907995b8c410273139ce7028cb4d861075954e0c70798edf041025d74acc701b233c86105164e6ca700486aa06100d85a450701b1d50c4100c3de1c85
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012200212")
    r6 (Op.raiseOdd.bits >>> 766) 562 (digits "102120202121212") (digits "2020202020")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.raiseOdd.marker false))
    proofPath Op.raiseOdd.bits 0 pulse (Turn.lead false)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.raiseOdd false :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Odd

namespace Even

def r0 := route 17 0x2865a3c4100954de4a70029a5884100407bb0a5009022a48500182504c500478ee4a500481e50a70008581861001822a507001658bc4100190264e7001096886100d83e31050719df248500d11d04c5079b3b6465
theorem r0_ok : Forward.inspect (digits "200212002021221") (digits "20212201212")
    r0 (Op.raiseOdd.bits >>> 0) 0 (digits "020212121210212") (digits "012201212")=true := by
  decide +kernel

def r1 := route 17 0x5d7de79004c588c4100300d9c850018046d4702722a2041029d8e44c50558472cc7078bf4c8410658206cc7025d7ba061079a3144a70031878c610283ec1d07078eead841025b8160a70288b9f041003bf2ae79
theorem r1_ok : Forward.inspect (digits "021212121021202") (digits "0122001")
    r1 (Op.raiseOdd.bits >>> 107) 78 (digits "200212002021221") (digits "20212201212")=true := by
  decide +kernel

def r2 := route 17 0x4813aca5002ff29cc7001004d8610031cfe0a70017d970610033302d0702a5ad4841026578eca70043542041004756c6790273d7d4410281f284a70015c4404100148e527900956f804102863810a7001916cc41
theorem r2_ok : Forward.inspect (digits "212102120202121") (digits "012121212")
    r2 (Op.raiseOdd.bits >>> 250) 182 (digits "021212121021202") (digits "0122001")=true := by
  decide +kernel

def r3 := route 17 0x10d2050700414a406102863850a70016c2986100300aa50700d106bc4100d81e648502a440d0c5078e5d3065009037a4c700401e3c61026856e6390288b9f441003bf2aa7902865a584100954de0a7004346f041
theorem r3_ok : Forward.inspect (digits "212020212121210") (digits "22201220")
    r3 (Op.raiseOdd.bits >>> 389) 277 (digits "212102120202121") (digits "012121212")=true := by
  decide +kernel

def r4 := route 17 0xc9d3b0e700486ad46100d8668465000556e4c70001de086100080330a500085ca4a70000cdbc610007f2650700481308410017d93085001013a4c500319105050692a9650706b1488821079a31b0c7004c0e5421
theorem r4_ok : Forward.inspect (digits "210212020212121") (digits "0202020202")
    r4 (Op.raiseOdd.bits >>> 530) 375 (digits "212020212121210") (digits "22201220")=true := by
  decide +kernel

def r5 := route 17 0xd6eeecc500cc69e065001012c4a50019022c850008021cc50014c6ee7900d866086100df5cb0c700173c54410017e6848500017864c50018cd50c5004815b0a500486f24a70019023c61004804e50700993b8841
theorem r5_ok : Forward.inspect (digits "102120202121212") (digits "2021220212")
    r5 (Op.raiseOdd.bits >>> 637) 454 (digits "210212020212121") (digits "0202020202")=true := by
  decide +kernel

def r6 := route 17 0x47d0527902a5ad004102657890a70043544c4100e11cde7907db978c410692a91d0706b148d821079a31e0c7004c0e70210010d22d0700414a48610286386ca70016c2a06100300ac50700d1068c4100d81e1c85
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012201212")
    r6 (Op.raiseOdd.bits >>> 766) 547 (digits "102120202121212") (digits "2021220212")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.raiseOdd.marker true))
    proofPath Op.raiseOdd.bits 0 pulse (Turn.lead true)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.raiseOdd true :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Even

end RaiseOdd

end Rule30.Grid.Revisit.ClockRail.Parity
