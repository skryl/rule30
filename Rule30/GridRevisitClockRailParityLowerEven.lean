import Rule30.GridRevisitClockRailParity

/-!
Both marker branches of the lowerEven record, checked against arbitrary incoming counts.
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
namespace LowerEven

namespace Odd

def r0 := route 17 0xd106bc4100d81e648500d6eed0c501b312b0650029b3a4c7007cde3c6102657de4a502863850a70016c2986100300aa50700d106bc4100d81e64e700d6f9886100ca013105068019248502891384c50288b36465
theorem r0_ok : Forward.inspect (digits "200212002021221") (digits "2020122012")
    r0 (Op.lowerEven.bits >>> 0) 0 (digits "020212121210212") (digits "012200212")=true := by
  decide +kernel

def r1 := route 17 0x2ff2b0850017c6a4c500d10984c502657de4a502863850a70016c2986100300aa50700d106bc4100d81e648500d6eed0c501b312b0650029b3a4c7007cde3c6102657de4a502863850a70016c2986100300aa507
theorem r1_ok : Forward.inspect (digits "210212020212121") (digits "020002020")
    r1 (Op.lowerEven.bits >>> 107) 78 (digits "200212002021221") (digits "2020122012")=true := by
  decide +kernel

def r2 := route 17 0xdf88d84100e119e0c7004813706100478eaca500481e1ca70008585861001822e10702865a704100954daca7004346c841004813eca5002ff2e0850017c6c4c50010d22e7900d8393c6100d6fa64c700303b0841
theorem r2_ok : Forward.inspect (digits "212002120020212") (digits "2122220122")
    r2 (Op.lowerEven.bits >>> 220) 160 (digits "210212020212121") (digits "020002020")=true := by
  decide +kernel

def r3 := route 17 0x7a17c084107a30d30c70696b2546106bc9f063907a17c144107a30d34c701c882006107566510a50696bd68a700d9a5946102726a350707185e8041079b2d10a700df88cc4100e119dcc7004813746100e154aa39
theorem r3_ok : Forward.inspect (digits "212002021221200") (digits "212222012212")
    r3 (Op.lowerEven.bits >>> 341) 246 (digits "212002120020212") (digits "2122220122")=true := by
  decide +kernel

def r4 := route 17 0x190228850007f310c5001806e945004804dd0700993bf44100c9d3aa990696b2586106bc9f623907a17c184107a30d24c701c8823c6107566564a50696bd50a700d9a5986102726a250707185ebc41079b2d64a7
theorem r4_ok : Forward.inspect (digits "212121021202021") (digits "02002122")
    r4 (Op.lowerEven.bits >>> 480) 341 (digits "212002021221200") (digits "212222012212")=true := by
  decide +kernel

def r5 := route 17 0x16c2c06100300ad10700d106984100d81e2507024111bc21026856e4c7028bc1882100d85cb0c500e154a63900df88cc4100e119dcc7004813746100478ea8a500481e10a70008584c61001822dd07001658f441
theorem r5_ok : Forward.inspect (digits "021221200212002") (digits "12122202")
    r5 (Op.lowerEven.bits >>> 625) 450 (digits "212121021202021") (digits "02002122")=true := by
  decide +kernel

def r6 := route 17 0x4756d2790273d780410281f290a70015c44c410047d05e7902a5ad0c410265789ca7004354584100e11ce27907db9798410692a9250706b148bc21079a31e4c7028cb4882100d109b0c502657da4a502863804a7
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012200212")
    r6 (Op.lowerEven.bits >>> 744) 536 (digits "021221200212002") (digits "12122202")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.lowerEven.marker false))
    proofPath Op.lowerEven.bits 0 pulse (Turn.lead false)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.lowerEven false :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Odd

namespace Even

def r0 := route 17 0x7cdcbc4101b3126485025df550c5068046b06500e119a4c70048133c6100478ee4a500481e50a70008581861001822a507001658bc4100190264e7001096886100d83e31050719df248500d11d04c5079b3b6465
theorem r0_ok : Forward.inspect (digits "200212002021221") (digits "2020020200")
    r0 (Op.lowerEven.bits >>> 0) 0 (digits "020212121210212") (digits "012201212")=true := by
  decide +kernel

def r1 := route 17 0x407bb0a5009022a48500182504c500478ee4a500481e50a700196e18610031c3a507007cdcbc4101b3126485025df550c5068046b06500e119a4c70048133c6100478ee4a500481e50a700196e18610031c3a507
theorem r1_ok : Forward.inspect (digits "210212020212121") (digits "012120002")
    r1 (Op.lowerEven.bits >>> 107) 78 (digits "200212002021221") (digits "2020020200")=true := by
  decide +kernel

def r2 := route 17 0x2865a584100954de0a7004346f041004813aca5002ff29cc70029a5d86101b382e0a700909c706100c3e42d0705d67ac8410680196c85028913e0c507f0a94465003bf2ae7902865a3c4100954de4a70029a58841
theorem r2_ok : Forward.inspect (digits "212002120020212") (digits "20212201212")
    r2 (Op.lowerEven.bits >>> 220) 159 (digits "210212020212121") (digits "012120002")=true := by
  decide +kernel

def r3 := route 17 0x78eea8841025b8130a70288b9d441003bf2867902865a144105169ab4a70511768041042f9a90a506582068c7025d7b9461079a3134a700318780610283ec1107078eeacc41025b815ca70288b9f441003bf2aa79
theorem r3_ok : Forward.inspect (digits "212002021221200") (digits "202122220212")
    r3 (Op.lowerEven.bits >>> 341) 241 (digits "212002120020212") (digits "20212201212")=true := by
  decide +kernel

def r4 := route 17 0xd81e288502a44090c5078e5d6865009037dcc700401e7461026856aa390288b9d841003bf2e27902865a184105169aa4a7051176bc41042f9ae4a506582050c7025d7b9861079a3124a7003187bc610283ec6507
theorem r4_ok : Forward.inspect (digits "212121021202021") (digits "0200121212")
    r4 (Op.lowerEven.bits >>> 480) 336 (digits "212002021221200") (digits "202122220212")=true := by
  decide +kernel

def r5 := route 17 0x17e6c061001003d10700434698410047ada507028569bc2100303b64c700073c88210007f630c50016c2a639000d2bcc410029b3dcc7007cde746102657da8a502863810a70016c2cc6100300add0700d106f441
theorem r5_ok : Forward.inspect (digits "021221200212002") (digits "02001212")
    r5 (Op.lowerEven.bits >>> 625) 435 (digits "212121021202021") (digits "0200121212")=true := by
  decide +kernel

def r6 := route 17 0x47d0527902a5ad004102657890a70043544c41004756de790273d78c410281f29ca70015c4584100148e627900d85b184100e509a5070288bc3c2100481ee4c7003313882100166db0c5004356a4a500d83d84a7
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012201212")
    r6 (Op.lowerEven.bits >>> 744) 521 (digits "021221200212002") (digits "02001212")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.lowerEven.marker true))
    proofPath Op.lowerEven.bits 0 pulse (Turn.lead true)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.lowerEven true :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Even

end LowerEven

end Rule30.Grid.Revisit.ClockRail.Parity
