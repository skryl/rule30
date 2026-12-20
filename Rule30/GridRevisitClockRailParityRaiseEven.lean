import Rule30.GridRevisitClockRailParity

/-!
Both marker branches of the raiseEven record, checked against arbitrary incoming counts.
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
namespace RaiseEven

namespace Odd

def r0 := route 17 0x319105050692a9650706b1488821079a31b0c7004c0e54210010d2050700414a406102863850a70016c2986100300aa50700d106bc4100d81e64e700d6f9886100ca013105068019248502891384c50288b36465
theorem r0_ok : Forward.inspect (digits "212020212121210") (digits "122012120")
    r0 (Op.raiseEven.bits >>> 0) 0 (digits "020212121210212") (digits "012200212")=true := by
  decide +kernel

def r1 := route 17 0x4346f0410047adad07028569c82100303b6cc700166ca02100080244c50007f5ae3900087bbc41000556e4c70001de086100080330a500085ca4a70000cdbc610007f2650700481308410017d93085001013a4c5
theorem r1_ok : Forward.inspect (digits "002120020212212") (digits "202020202")
    r1 (Op.raiseEven.bits >>> 107) 84 (digits "212020212121210") (digits "122012120")=true := by
  decide +kernel

def r2 := route 17 0xd85b384100e509e9070288bc144100d85b34c50288a5a86500481390a5002ff2e8850017c6dcc50010d2367900d839486100d6fa6cc700303b2041002ff2c4c70043468c6100d83d9ca70017e6d861001003e107
theorem r2_ok : Forward.inspect (digits "021200202122120") (digits "2021221212")
    r2 (Op.raiseEven.bits >>> 228) 169 (digits "002120020212212") (digits "202020202")=true := by
  decide +kernel

def r3 := route 17 0x25d74e0c701b233f06105164e2ca700486ac86100d85a6d0701b1d5204100c3de4485009029acc500ca011d050680196c85028913e0c50288b34465004756ae790273d7bc410281f2e4a70015c4084100148e3279
theorem r3_ok : Forward.inspect (digits "121212102120202") (digits "02002020202")
    r3 (Op.raiseEven.bits >>> 353) 260 (digits "021200202122120") (digits "2021221212")=true := by
  decide +kernel

def r4 := route 17 0x401e1861026856a6390288b9cc4102a30ade790694528c410757411ca707120ad84107e91860a5025d74c4c701b2338c6105164e1ca7028911586102a5ac6107069452f0410757412ca707120ac84107e9186ca5
theorem r4_ok : Forward.inspect (digits "221200212002021") (digits "212000002")
    r4 (Op.raiseEven.bits >>> 500) 365 (digits "121212102120202") (digits "02002020202")=true := by
  decide +kernel

def r5 := route 17 0x28569d82100303b60c700073cf0210007f62cc50016c29e39000d2bc0410029b3d0c7007cde186102657da4a502863804a70016c2c06100300ad10700d106984100d81e248502a44084c5078e5d6465009037d0c7
theorem r5_ok : Forward.inspect (digits "212002120020212") (digits "12212001212")
    r5 (Op.raiseEven.bits >>> 637) 459 (digits "221200212002021") (digits "212000002")=true := by
  decide +kernel

def r6 := route 17 0x4756d2790273d780410281f290a70015c44c4100148e5e7900d85b0c4100e5099d070288bc582100481ee0c7003313f02100166dacc50043569ca500d83deca70017e6a061001003c5070043468c410047ad9d07
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012200212")
    r6 (Op.raiseEven.bits >>> 762) 543 (digits "212002120020212") (digits "12212001212")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.raiseEven.marker false))
    proofPath Op.raiseEven.bits 0 pulse (Turn.lead false)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.raiseEven false :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Odd

namespace Even

def r0 := route 17 0x180685050018cc64e70018cc086100173c30c70016c2d441000ffd84c7001823c06100481e50a70008581861001822a507001658bc4100190264e7001096886100d83e31050719df248500d11d04c5079b3b6465
theorem r0_ok : Forward.inspect (digits "212020212121210") (digits "12121212")
    r0 (Op.raiseEven.bits >>> 0) 0 (digits "020212121210212") (digits "012201212")=true := by
  decide +kernel

def r1 := route 17 0xd106f04100d81e2d07024111c821026856ecc7028bc1a02100d85cc4c500e154ae3900df88bc4100e119e4c7004813086100478eb0a500481e24a70008583c61001822e507001658884100190230850007f324c5
theorem r1_ok : Forward.inspect (digits "002120020212212") (digits "2020122012")
    r1 (Op.raiseEven.bits >>> 107) 84 (digits "212020212121210") (digits "12121212")=true := by
  decide +kernel

def r2 := route 17 0xd839386100d6fa68c700303b1441001651b48500026b28c500084710c500180768c500d7235cc500d81a369906b148c821079a31ecc7004c0e20210010d2450700414a0c610286381ca70016c2d86100300ae107
theorem r2_ok : Forward.inspect (digits "021200202122120") (digits "0202121212")
    r2 (Op.raiseEven.bits >>> 228) 169 (digits "002120020212212") (digits "2020122012")=true := by
  decide +kernel

def r3 := route 17 0x481e60a70008587061001822ad0702865a484100954deca7004346a041004813c4a5001651ac8500026b1cc50008476cc500180760c500d72344c500d81a2e9906b148bc21079a31e4c7004c0e08210010d23279
theorem r3_ok : Forward.inspect (digits "121212102120202") (digits "021221212")
    r3 (Op.raiseEven.bits >>> 353) 263 (digits "021200202122120") (digits "0202121212")=true := by
  decide +kernel

def r4 := route 17 0x993b984100c9d3a6990696b24c6106bc9f5e3907a17c0c4107a30d1cc701c882586107566560a50696bd44a700d9a58c6102726a1d0707185ed841079b2d60a700df88f04100e119acc7004813486100478eeca5
theorem r4_ok : Forward.inspect (digits "221200212002021") (digits "2021212220")
    r4 (Op.raiseEven.bits >>> 500) 368 (digits "121212102120202") (digits "021221212")=true := by
  decide +kernel

def r5 := route 17 0x24111d821026856e0c7028bc1f02100d85cacc500e1549e3900df88c04100e119d0c7004813186100478ea4a500481e04a70008584061001822d107001658984100190224850007f304c5001806e545004804d107
theorem r5_ok : Forward.inspect (digits "212002120020212") (digits "12212000002")
    r5 (Op.raiseEven.bits >>> 637) 465 (digits "221200212002021") (digits "2021212220")=true := by
  decide +kernel

def r6 := route 17 0x47d0527902a5ad004102657890a70043544c4100e11cde7907db978c410692a91d0706b148d821079a31e0c7028cb4f02100d109acc502657d9ca50286386ca70016c2a06100300ac50700d1068c4100d81e1d07
theorem r6_ok : Forward.inspect (digits "020212121210212") (digits "012201212")
    r6 (Op.raiseEven.bits >>> 762) 558 (digits "212002120020212") (digits "12212000002")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++(r3++(r4++(r5++r6))))))

theorem checked : Forward.inspect pulse (Turn.lead (Op.raiseEven.marker true))
    proofPath Op.raiseEven.bits 0 pulse (Turn.lead true)=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok (Forward.join r3_ok (Forward.join r4_ok (Forward.join r5_ok r6_ok))))))

theorem works : Transport Op.raiseEven true :=
  fun h v w => Turn.advance h checked rfl rfl v w

end Even

end RaiseEven

end Rule30.Grid.Revisit.ClockRail.Parity
