import Rule30.GridRevisitClockRailParity

/-!
Both marker branches of the inc record, checked against arbitrary incoming counts.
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
namespace Inc

namespace Odd

def r0 := route 17 0xd8393c6100d6fa64c700303b0841002ff2b0850017c6a4c500d10984c502657de4a502863850a70016c2986100300aa50700d106bc4100d81e64e700d6f9886100ca013105068019248502891384c50288b36465
theorem r0_ok : Forward.inspect (digits "200212002021221") (digits "0202121212")
    r0 (Op.inc.bits >>> 0) 0 (digits "020212121210212") (digits "012200212")=true := by
  decide +kernel

def r1 := route 17 0x11815e9902722a0c41029d8e1cc50558476cc7078bf4a0410658204485028baf2d07017750c861071872eca7004b48a06100ccd2450707db978c410692a91d0706b148d821079a31e0c7004c0e70210010d22e79
theorem r1_ok : Forward.inspect (digits "021212121021202") (digits "12212001")
    r1 (Op.inc.bits >>> 107) 81 (digits "200212002021221") (digits "0202121212")=true := by
  decide +kernel

def r2 := route 17 0x7185ef441079b2d28a700df88b84100e119e8c7004813146100e154b63900df88c84100e119ecc7004813206100144cc63900109ad4410047cd04c7001823c0610048085239004814804100196e10c70010e5cc61
theorem r2_ok : Forward.inspect (digits "120021200202122") (digits "202002020202")
    r2 (Op.inc.bits >>> 250) 185 (digits "021212121021202") (digits "12212001")=true := by
  decide +kernel

def r3 := route 17 0x18229d07001658d84100190260850007f344c5001806ad450048049d0700993bd84100c9d3e2990696b2186106bc9f263907a17c4c4107a30d5cc701c882746107566528a50696bd10a700d9a5cc6102726a5d07
theorem r3_ok : Forward.inspect (digits "202121212102120") (digits "00212212")
    r3 (Op.inc.bits >>> 403) 287 (digits "120021200202122") (digits "202002020202")=true := by
  decide +kernel

def r4 := route 17 0x4813706100478eaca500481e1ca70008585861001822e107001658f0410019022c850007f31cc5001806ed050018cc60e70018cc706100173c2cc70016c2c841000ffdecc7001823a06100481e44a70008580c61
theorem r4_ok : Forward.inspect (digits "002120020212212") (digits "202121212")
    r4 (Op.inc.bits >>> 548) 399 (digits "202121212102120") (digits "00212212")=true := by
  decide +kernel

def r5 := route 17 0x7f0a91065003bf2ea7902865a704100954daca70029a5c84100407beca5009022e08500182544c500478eaca500481e1ca700196e58610031c3e107024b9b70410792a22ce707a3d7c861068046ec6500e119e0c7
theorem r5_ok : Forward.inspect (digits "202021212121021") (digits "120121212122")
    r5 (Op.inc.bits >>> 651) 478 (digits "002120020212212") (digits "202121212")=true := by
  decide +kernel

def r6 := route 17 0x47d0527907995b804102731390e7028cb4cc61075954dcc70798edf441025d74a8c701b233b86105164e68a700486a946100d85a350701b1d5004100c3de1085009029e8c500ca015d050680193485028913a8c5
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012201212")
    r6 (Op.inc.bits >>> 780) 566 (digits "202021212121021") (digits "120121212122")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.inc.marker false))
    proofPath Op.inc.bits 0 pulse (Turn.lead false)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.inc false :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Odd

namespace Even

def r0 := route 17 0x2865a3c4100954de4a70029a5884100407bb0a5009022a48500182504c500478ee4a500481e50a70008581861001822a507001658bc4100190264e7001096886100d83e31050719df248500d11d04c5079b3b6465
theorem r0_ok : Forward.inspect (digits "200212002021221") (digits "20212201212")
    r0 (Op.inc.bits >>> 0) 0 (digits "020212121210212") (digits "012201212")=true := by
  decide +kernel

def r1 := route 17 0x5d7de79004c588c4100300d9c850018046d4702722a2041029d8e44c50558472cc7078bf4c8410658206cc7025d7ba061079a3144a70031878c610283ec1d07078eead841025b8160a70288b9f041003bf2ae79
theorem r1_ok : Forward.inspect (digits "021212121021202") (digits "0122001")
    r1 (Op.inc.bits >>> 107) 78 (digits "200212002021221") (digits "20212201212")=true := by
  decide +kernel

def r2 := route 17 0x17e6f461004345a9070273d7b8410281f2e8a70015c414410047d0367902a5ad4841026578eca70043542041004756c6790273d7d4410281f284a70015c4404100148e527900956f804102863810a7001916cc41
theorem r2_ok : Forward.inspect (digits "120021200202122") (digits "02001212")
    r2 (Op.inc.bits >>> 250) 182 (digits "021212121021202") (digits "0122001")=true := by
  decide +kernel

def r3 := route 17 0x300a9d0700d106d84100d81e608502a440c4c5078e5d2c650090379cc700401e5861026856e2390288b99841003bf2a67902865a4c4100954ddca7004346f441004813a8a5002ff290c7004346cc6100d83ddca7
theorem r3_ok : Forward.inspect (digits "202121212102120") (digits "000202020")
    r3 (Op.inc.bits >>> 403) 286 (digits "120021200202122") (digits "02001212")=true := by
  decide +kernel

def r4 := route 17 0x1de70610008032ca500085c9ca70000cdd8610007f2610700481370410017d92c850010139cc50031916d050692a9610706b148f021079a31acc7004c0e48210010d26d0700414a206102863844a70016c28c61
theorem r4_ok : Forward.inspect (digits "002120020212212") (digits "201220")
    r4 (Op.inc.bits >>> 548) 384 (digits "202121212102120") (digits "000202020")=true := by
  decide +kernel

def r5 := route 17 0x80210c50014c6ea7900d866706100df5cacc700173c48410017e6ec8500017860c50018cd44c5004815aca500486f1ca70019025861004804e10700993bf04100c9d3ace700486ac86100d866ec65000556e0c7
theorem r5_ok : Forward.inspect (digits "202021212121021") (digits "2121212")
    r5 (Op.inc.bits >>> 651) 463 (digits "002120020212212") (digits "201220")=true := by
  decide +kernel

def r6 := route 17 0x4756d27907db9780410692a9110706b148cc21079a31dcc7004c0e74210010d2290700414a386102863868a70016c2946100300ab50700d106804100d81e108500d6eee8c500cc69dc65001012b4a50019022885
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012200212")
    r6 (Op.inc.bits >>> 780) 557 (digits "202021212121021") (digits "2121212")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.inc.marker true))
    proofPath Op.inc.bits 0 pulse (Turn.lead true)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.inc true :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Even

end Inc

end Rule30.Grid.Revisit.ClockRail.Parity
