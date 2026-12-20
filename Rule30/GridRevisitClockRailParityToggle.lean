import Rule30.GridRevisitClockRailParity

/-!
Both marker branches of the toggle record, checked against arbitrary incoming counts.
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
namespace Toggle

namespace Odd

def r0 := route 17 0x1096986100d83e25050719df048500d11d64c5079b3b50650047d0327902a5ad3841026578e8a70043541441004756b6790273d7c8410281f2eca70015c420410047d0467902a5ad544102657884a70043544041
theorem r0_ok : Forward.inspect (digits "221200212002021") (digits "02122120")
    r0 (Op.toggle.bits >>> 0) 0 (digits "020212121210212") (digits "012200212")=true := by
  decide +kernel

def r1 := route 17 0x283ec6d07078eeaa041025b8144a70288b98c41003bf29e7902865a404100954dd0a70029a5984100407ba4a5009022848500182564c500478ed0a500481e30a700085854610018228507001658c04100190250e7
theorem r1_ok : Forward.inspect (digits "102120202121212") (digits "00202020212")
    r1 (Op.toggle.bits >>> 157) 108 (digits "221200212002021") (digits "02122120")=true := by
  decide +kernel

def r2 := route 17 0x1909746100486f28a70019023861004804e90700956f944102863834a700191680410005d79279004c58a04100300dc4e700d8390c610558471cc7078bf4d84106582060c7025d7bf061079a312ca7003187c861
theorem r2_ok : Forward.inspect (digits "120021200202122") (digits "20202122")
    r2 (Op.toggle.bits >>> 284) 198 (digits "102120202121212") (digits "00202020212")=true := by
  decide +kernel

def r3 := route 17 0x2865a4c4100954ddca7004346f441004813a8a5002ff290850017c6e8c50010d25d0700414a746102863828a70016c2b86100300ae90700d106944100d81e348500d6eea8c500cc699065001012e8a5000721dcc7
theorem r3_ok : Forward.inspect (digits "122120021200202") (digits "20212201212")
    r3 (Op.toggle.bits >>> 401) 282 (digits "120021200202122") (digits "20202122")=true := by
  decide +kernel

def r4 := route 17 0x29a5984100407ba4a5009022848500182564c500478ed0a500481e30a700085854610018228507001658c04100190250850007f330c5001806a5050018cc04a70000d94041000031d29900085800610018229107
theorem r4_ok : Forward.inspect (digits "221200212002021") (digits "202020200")
    r4 (Op.toggle.bits >>> 510) 359 (digits "122120021200202") (digits "20212201212")=true := by
  decide +kernel

def r5 := route 17 0x7f0a91065003bf2ea7902865a704105169aaca7051176c841042f9aeca506582060c7025d7bf061079a312ca7003187c8610283ec6d07078eeaa041025b8144a70288b98c41003bf29e7902865a404100954dd0a7
theorem r5_ok : Forward.inspect (digits "202021212121021") (digits "120121212122")
    r5 (Op.toggle.bits >>> 637) 455 (digits "221200212002021") (digits "202020200")=true := by
  decide +kernel

def r6 := route 17 0x47d0527907995b804102731390e7028cb4cc61075954dcc70798edf441025d74a8c701b233b86105164e68a700486a946100d85a350701b1d5004100c3de1085009029e8c500ca015d050680193485028913a8c5
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012201212")
    r6 (Op.toggle.bits >>> 780) 551 (digits "202021212121021") (digits "120121212122")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.toggle.marker false))
    proofPath Op.toggle.bits 0 pulse (Turn.lead false)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.toggle false :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Odd

namespace Even

def r0 := route 17 0xd6f9986100ca0125050680190485028913e4c50288b35065004756b2790273d7b8410281f2e8a70015c414410047d0367902a5ad4841026578eca70043542041004756c6790273d7d4410281f284a70015c44041
theorem r0_ok : Forward.inspect (digits "221200212002021") (digits "0212220212")
    r0 (Op.toggle.bits >>> 0) 0 (digits "020212121210212") (digits "012201212")=true := by
  decide +kernel

def r1 := route 17 0x692a96d0706b148a021079a31c4c7004c0e0c210010d21e7900d839406100d6fa50c700303b1841002ff2a4850017c684c500d109e4c502657dd0a502863830a70016c2d46100300a850700d106c04100d81e50e7
theorem r1_ok : Forward.inspect (digits "102120202121212") (digits "020012202121")
    r1 (Op.toggle.bits >>> 157) 108 (digits "221200212002021") (digits "0212220212")=true := by
  decide +kernel

def r2 := route 17 0x28911746102a5ac2907069452b841075b86e8a70285599441009037b4c70045aa8061003e54129907cf792021078369c4c70759f18c21028baf1d07017750d861071872e0a7004b48f06100ccd22d0707db97c841
theorem r2_ok : Forward.inspect (digits "120021200202122") (digits "02021221212")
    r2 (Op.toggle.bits >>> 284) 200 (digits "102120202121212") (digits "020012202121")=true := by
  decide +kernel

def r3 := route 17 0x28cb4cc61075954dcc70798edf441025d74a8850031c610c502883568a505164e5ca7028911746102a5ac2907069452b84107574168a707120a944107e91834a5025d74a8850031c610c502883568a505164e5ca7
theorem r3_ok : Forward.inspect (digits "122120021200202") (digits "02020122212")
    r3 (Op.toggle.bits >>> 401) 286 (digits "120021200202122") (digits "02021221212")=true := by
  decide +kernel

def r4 := route 17 0xd7739841003187a48500072a04c500326e64c50288bc50a5028915b0a700d939d4610288ab05070288b9c04100d810d085004355b0c500d827a50507e9e884a702a34dc04100bb24d27907995b804102731390e7
theorem r4_ok : Forward.inspect (digits "221200212002021") (digits "1212201212")
    r4 (Op.toggle.bits >>> 510) 362 (digits "122120021200202") (digits "02020122212")=true := by
  decide +kernel

def r5 := route 17 0x80210c50048086a39004448f04100300dacc7003038c861004356eca500d83de0a70017e6f061001003ad07004346c8410047aded07028569a021007d1e44c700e1150c210014c69e7900d866406101c605d0c7
theorem r5_ok : Forward.inspect (digits "202021212121021") (digits "2121212")
    r5 (Op.toggle.bits >>> 637) 456 (digits "221200212002021") (digits "1212201212")=true := by
  decide +kernel

def r6 := route 17 0x4756d27907db9780410692a9110706b148cc21079a31dcc7004c0e74210010d2290700414a386102863868a70016c2946100300ab50700d106804100d81e108500d6eee8c500cc69dc65001012b4a50019022885
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012200212")
    r6 (Op.toggle.bits >>> 780) 557 (digits "202021212121021") (digits "2121212")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.toggle.marker true))
    proofPath Op.toggle.bits 0 pulse (Turn.lead true)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.toggle true :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Even

end Toggle

end Rule30.Grid.Revisit.ClockRail.Parity
