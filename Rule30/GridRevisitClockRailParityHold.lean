import Rule30.GridRevisitClockRailParity

/-!
Both marker branches of the hold record, checked against arbitrary incoming counts.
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
namespace Hold

namespace Odd

def r0 := route 17 0x16c2806100300a910700d106cc4100d81e5ce700d6f9f46100ca0129050680191085028913e8c50288b35c65004756b6790273d7c8410281f2eca70015c420410047d0467902a5ad544102657884a70043544041
theorem r0_ok : Forward.inspect (digits "202122120021200") (digits "12122202")
    r0 (Op.hold.bits >>> 0) 0 (digits "020212121210212") (digits "012200212")=true := by
  decide +kernel

def r1 := route 17 0x2ff2e4c7004346886100d83db0a70017e6d4610010038507004346c0410047add107028569982100303b24c700073cbc210007f664c50016c2d239000d2b80410029b390c7007cde4c6102657ddca502863834a7
theorem r1_ok : Forward.inspect (digits "121210212020212") (digits "020002020")
    r1 (Op.hold.bits >>> 139) 100 (digits "202122120021200") (digits "12122202")=true := by
  decide +kernel

def r2 := route 17 0x558472cc7078bf4c8410658206c85028baf6107017750f061071872aca7004b48c86100ccd26d0707db97a0410692a9450706b1488c21079a319cc7004c0e58210010d2627900d839186100d6fa24c700303b3c41
theorem r2_ok : Forward.inspect (digits "212102120202121") (digits "121222021220")
    r2 (Op.hold.bits >>> 264) 187 (digits "121210212020212") (digits "020002020")=true := by
  decide +kernel

def r3 := route 17 0xe1ce84c50798ede639051176f441042f9aa8a50658201085028baf69070177509461071872b4a7004b48806100ccd2110707db97cc410692a95d0706b148f421079a31a8c7004c0e38210010d26a7900d8397061
theorem r3_ok : Forward.inspect (digits "212020212121210") (digits "2220212122")
    r3 (Op.hold.bits >>> 385) 274 (digits "212102120202121") (digits "121222021220")=true := by
  decide +kernel

def r4 := route 17 0x2657dc4a50286382ca70016c2c86100300aed0700d106a04100d81e448500d6eeacc500cc699c65001012eca5001902608500080244c50002442e79000de63c61008ff1e4a500ca0150c700c9d39821004814a4c5
theorem r4_ok : Forward.inspect (digits "120202121212102") (digits "12121212202")
    r4 (Op.hold.bits >>> 526) 375 (digits "212020212121210") (digits "2220212122")=true := by
  decide +kernel

def r5 := route 17 0x80210c50007f5ea3900087bf041000556acc70001de48610008036ca500085ce0a70000cdf0610007f22d07004c58c84100300dece700d839206100d6fa44c700303b0c41002ff29c850017c6ecc500d109e0c5
theorem r5_ok : Forward.inspect (digits "202021212121021") (digits "2121212")
    r5 (Op.hold.bits >>> 655) 466 (digits "120202121212102") (digits "12121212202")=true := by
  decide +kernel

def r6 := route 17 0x4756d27907db9780410692a9110706b148cc21079a31dcc7004c0e74210010d2290700414a386102863868a70016c2946100300ab50700d106804100d81e108500d6eee8c500cc69dc65001012b4a50019022885
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012200212")
    r6 (Op.hold.bits >>> 780) 557 (digits "202021212121021") (digits "2121212")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.hold.marker false))
    proofPath Op.hold.bits 0 pulse (Turn.lead false)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.hold false :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Odd

namespace Even

def r0 := route 17 0x85800610018229107001658cc410019025ce7001096f46100d83e29050719df108500d11d68c5079b3b5c650047d0367902a5ad4841026578eca70043542041004756c6790273d7d4410281f284a70015c44041
theorem r0_ok : Forward.inspect (digits "202122120021200") (digits "0202122")
    r0 (Op.hold.bits >>> 0) 0 (digits "020212121210212") (digits "012201212")=true := by
  decide +kernel

def r1 := route 17 0x10d2650700414a086102863830a70016c2d46100300a850700d106c04100d81e51070241119821026856a4c7028bc1bc2100d85ce4c500e154d23900df88804100e11990c70048134c6100478edca500481e34a7
theorem r1_ok : Forward.inspect (digits "121210212020212") (digits "22201220")
    r1 (Op.hold.bits >>> 139) 100 (digits "202122120021200") (digits "0202122")=true := by
  decide +kernel

def r2 := route 17 0x757412ca707120ac84107e9186ca5025d74e0c701b233f06105164e2ca7028911486102a5ac6d07069452a041075b86c4a70285598c410090379cc70045aad86100d81a629906b1489821079a31a4c7004c0e3c21
theorem r2_ok : Forward.inspect (digits "212102120202121") (digits "020212212012")
    r2 (Op.hold.bits >>> 264) 189 (digits "121210212020212") (digits "22201220")=true := by
  decide +kernel

def r3 := route 17 0x696ab8465009439e679024b9b74410792a22885029d8e10c505584768c7078bf4944106582034c7025d7b8061079a3110a7003187cc610283ec5d07078eeaf441025b8128a70288b9b84102a30aea79069452f041
theorem r3_ok : Forward.inspect (digits "212020212121210") (digits "120121212121")
    r3 (Op.hold.bits >>> 385) 272 (digits "212102120202121") (digits "020212212012")=true := by
  decide +kernel

def r4 := route 17 0x2883544a505164e2ca700486ac86100d85a6d0701b1d5204100c3de4485009029acc500ca011d050680196c85028913e0c50288b34465001414ae7900946f3c410273d0e48500458fd14706e3db184106970c24c5
theorem r4_ok : Forward.inspect (digits "120202121212102") (digits "12202021212")
    r4 (Op.hold.bits >>> 526) 369 (digits "212020212121210") (digits "120121212121")=true := by
  decide +kernel

def r5 := route 17 0x7f0a9106502a30aea79069452f0410757412ca707120ac84107e9186ca5025d74e0c701b233f06105164e2ca7028911486102a5ac6d07069452a04107574144a707120a8c4107e9181ca5025d74ec850031c660c5
theorem r5_ok : Forward.inspect (digits "202021212121021") (digits "120121212122")
    r5 (Op.hold.bits >>> 655) 466 (digits "120202121212102") (digits "12202021212")=true := by
  decide +kernel

def r6 := route 17 0x47d0527907995b804102731390e7028cb4cc61075954dcc70798edf441025d74a8c701b233b86105164e68a700486a946100d85a350701b1d5004100c3de1085009029e8c500ca015d050680193485028913a8c5
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012201212")
    r6 (Op.hold.bits >>> 780) 551 (digits "202021212121021") (digits "120121212122")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.hold.marker true))
    proofPath Op.hold.bits 0 pulse (Turn.lead true)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.hold true :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Even

end Hold

end Rule30.Grid.Revisit.ClockRail.Parity
