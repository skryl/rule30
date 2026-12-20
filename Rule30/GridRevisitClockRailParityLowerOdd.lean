import Rule30.GridRevisitClockRailParity

/-!
Both marker branches of the lowerOdd record, checked against arbitrary incoming counts.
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
namespace LowerOdd

namespace Odd

def r0 := route 17 0x90229c850018256cc500478ee0a500481e44a70008580c610018229d07001658d84100190260e7001096f06100d83e2d050719df1c8500d11d6cc5079b3b60650047d0467902a5ad544102657884a70043544041
theorem r0_ok : Forward.inspect (digits "202121212102120") (digits "0200202020")
    r0 (Op.lowerOdd.bits >>> 0) 0 (digits "020212121210212") (digits "012200212")=true := by
  decide +kernel

def r1 := route 17 0x2ff2e4c7004346886100d83db0a70017e6d46100434585070273d7c0410281f2d0a70015c418410047d02679078eeacc41025b815ca70288b9f441003bf2aa7902865a584100954de0a70029a5f04100407baca5
theorem r1_ok : Forward.inspect (digits "121210212020212") (digits "020002020")
    r1 (Op.lowerOdd.bits >>> 127) 92 (digits "202121212102120") (digits "0200202020")=true := by
  decide +kernel

def r2 := route 17 0x2865a0c4105169a9ca7051176d841042f9ae0a506582044c7025d7b8c61079a311ca7003187d8610283ec6107078eeaf041025b812ca70288b9c841003bf2ee7902865a084100954db0a7004346d44100481384a5
theorem r2_ok : Forward.inspect (digits "212212002120020") (digits "20212201212")
    r2 (Op.lowerOdd.bits >>> 266) 187 (digits "121210212020212") (digits "020002020")=true := by
  decide +kernel

def r3 := route 17 0xd6ee84c501b312e4650029b3d0c7007cde186102657da4a502863804a70016c2c06100300ad10700d106984100d81e248502a44084c5078e5d6465009037d0c700401e1861026856a6390288b9cc41003bf2de79
theorem r3_ok : Forward.inspect (digits "212020212121210") (digits "2021220212")
    r3 (Op.lowerOdd.bits >>> 385) 268 (digits "212212002120020") (digits "20212201212")=true := by
  decide +kernel

def r4 := route 17 0x7cde186102657da4a502863804a70016c2c06100300ad10700d106984100d81e248500d6ee84c501b312e4650029b3d0c7007cde186102657da4a502863804a70016c2c06100300ad10700d106984100d81e2485
theorem r4_ok : Forward.inspect (digits "221200212002021") (digits "2120020200")
    r4 (Op.lowerOdd.bits >>> 532) 369 (digits "212020212121210") (digits "2021220212")=true := by
  decide +kernel

def r5 := route 17 0x28569d82100303b60c700073cf0210007f62cc50016c29e39000d2bc0410029b3d0c7007cde186102657da4a502863804a70016c2c06100300ad10700d106984100d81e248500d6ee84c501b312e4650029b3d0c7
theorem r5_ok : Forward.inspect (digits "212002120020212") (digits "12212001212")
    r5 (Op.lowerOdd.bits >>> 637) 444 (digits "221200212002021") (digits "2120020200")=true := by
  decide +kernel

def r6 := route 17 0x4756d2790273d780410281f290a70015c44c4100148e5e7900d85b0c4100e5099d070288bc582100481ee0c7003313f02100166dacc50043569ca500d83deca70017e6a061001003c5070043468c410047ad9d07
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012200212")
    r6 (Op.lowerOdd.bits >>> 762) 528 (digits "212002120020212") (digits "12212001212")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.lowerOdd.marker false))
    proofPath Op.lowerOdd.bits 0 pulse (Turn.lead false)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.lowerOdd false :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Odd

namespace Even

def r0 := route 17 0x17c69cc500d109ecc502657de0a502863844a70016c28c6100300a9d0700d106d84100d81e60e700d6f9f06100ca012d050680191c85028913ecc50288b36065004756c6790273d7d4410281f284a70015c44041
theorem r0_ok : Forward.inspect (digits "202121212102120") (digits "21200212")
    r0 (Op.lowerOdd.bits >>> 0) 0 (digits "020212121210212") (digits "012201212")=true := by
  decide +kernel

def r1 := route 17 0x5164e64a7028911086102a5ac3107069452d441075b8684a7028559c041009037d0c70045aa986100d81a269906b148cc21079a31dcc7004c0e74210010d22a7900d839586100d6fa60c700303b7041002ff2ac85
theorem r1_ok : Forward.inspect (digits "121210212020212") (digits "021221212020")
    r1 (Op.lowerOdd.bits >>> 127) 94 (digits "202121212102120") (digits "21200212")=true := by
  decide +kernel

def r2 := route 17 0x7a17c0c4107a30d1cc701c882586107566560a50696bd44a700d9a58c6102726a1d0707185ed841079b2d60a700df88f04100e119acc7004813486100e154ee3900df88884100e119b0c70288b9d46102883504a5
theorem r2_ok : Forward.inspect (digits "212212002120020") (digits "212222012212")
    r2 (Op.lowerOdd.bits >>> 266) 190 (digits "121210212020212") (digits "021221212020")=true := by
  decide +kernel

def r3 := route 17 0x25df504c5068046e46500e119d0c7004813186100478ea4a500481e04a70008584061001822d107001658984100190224850007f304c5001806e545004804d10700993b984100c9d3a6990696b24c6106bc9f5e39
theorem r3_ok : Forward.inspect (digits "212020212121210") (digits "20202120202")
    r3 (Op.lowerOdd.bits >>> 385) 273 (digits "212212002120020") (digits "212222012212")=true := by
  decide +kernel

def r4 := route 17 0x4813186100478ea4a500481e04a700196e40610031c3d107007cdc984101b3122485025df504c5068046e46500e119d0c7004813186100478ea4a500481e04a700196e40610031c3d107007cdc984101b3122485
theorem r4_ok : Forward.inspect (digits "221200212002021") (digits "202121212")
    r4 (Op.lowerOdd.bits >>> 532) 384 (digits "212020212121210") (digits "20202120202")=true := by
  decide +kernel

def r5 := route 17 0x24111d821026856e0c7028bc1f02100d85cacc500e1549e3900df88c04100e119d0c7004813186100478ea4a500481e04a700196e40610031c3d107007cdc984101b3122485025df504c5068046e46500e119d0c7
theorem r5_ok : Forward.inspect (digits "212002120020212") (digits "12212000002")
    r5 (Op.lowerOdd.bits >>> 637) 459 (digits "221200212002021") (digits "202121212")=true := by
  decide +kernel

def r6 := route 17 0x47d0527902a5ad004102657890a70043544c4100e11cde7907db978c410692a91d0706b148d821079a31e0c7028cb4f02100d109acc502657d9ca50286386ca70016c2a06100300ac50700d1068c4100d81e1d07
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012201212")
    r6 (Op.lowerOdd.bits >>> 762) 543 (digits "212002120020212") (digits "12212000002")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.lowerOdd.marker true))
    proofPath Op.lowerOdd.bits 0 pulse (Turn.lead true)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.lowerOdd true :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Even

end LowerOdd

end Rule30.Grid.Revisit.ClockRail.Parity
