import Rule30.GridRevisitClockRailParityQuintCodes

/-!
The two input states use exactly the same physical plate.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Quint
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


namespace OpenLow

def r0 := route 18 0x10d22e7900d8393c6100d6fa64c700303b0841002ff2b0850017c6a4c500d10984c502657de4a502863850a70016c2986100300aa50700d106bc4100d81e64e700d6f9886100ca01310516b7fb248502891384c50288b36465
theorem r0_ok : Forward.inspect (digits "212102120202121") (digits "22201220")
    r0 (openBits >>> 0) 0 (digits "020212121210212") (digits "012200212")=true := by
  decide +kernel

def r1 := route 18 0x13804eeca516ce9f60a7078ec8f0610f3619ad07141839c841130dd66ca716ce0d204106ce3a44c70f408d0c6114aaec9ca50f3463eca7028bef2061078ec5c5070ff7888c4116ca8b1d0716e92ad821079a31e0c7004c0e7021
theorem r1_ok : Forward.inspect (digits "102120202121212") (digits "1220202120121")
    r1 (openBits >>> 134) 100 (digits "212102120202121") (digits "22201220")=true := by
  decide +kernel

def r2 := route 18 0x16cc34c041179368d0a70285599841009037a4a500d939848500993d64c501b07dd0c5025d8bb29913c3f7384116c9c7e8c50fbefedca516ae3134c715779e80210f42ec90c506bc9f6a3907a17c70410fbefe2cc7160e5cc861
theorem r2_ok : Forward.inspect (digits "021221200212002") (digits "2021220121212")
    r2 (openBits >>> 244) 178 (digits "102120202121212") (digits "1220202120121")=true := by
  decide +kernel

def r3 := route 17 0x79a31a4c7004c0e3c210010d2650700414a086102863830a70016c2d46100300a850700d106c04100d81e510715a043182106c33224c713d0be3c2107da62e4c516ce0fd0a5154e3030a7028911546102a5ac0507
theorem r3_ok : Forward.inspect (digits "212121210212020") (digits "121212121212")
    r3 (openBits >>> 392) 282 (digits "021221200212002") (digits "2021220121212")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++r3)))

theorem checked : Forward.inspect openClock (digits "121212121212")
    proofPath openBits 0 pulse (digits "012200212")=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok r3_ok)))

end OpenLow

namespace OpenHigh

def r0 := route 18 0x3bf2ae7902865a3c4100954de4a70029a5884100407bb0a5009022a48500182504c500478ee4a500481e50a70008581861001822a507001658bc4100190264e7001096886100d83e31050719df248500d11d04c5079b3b6465
theorem r0_ok : Forward.inspect (digits "212102120202121") (digits "012200021")
    r0 (openBits >>> 0) 0 (digits "020212121210212") (digits "012201212")=true := by
  decide +kernel

def r1 := route 18 0x141301eca5154951e0c704662ef061154e302ca7028911486102a5ac6d0716cc34a0410d328bc4a70511768c41042f9a9ca51690026cc7025d7ba061079a3144a70031878c610283ec1d07078eead841025b8160a70288b9f041
theorem r1_ok : Forward.inspect (digits "102120202121212") (digits "0121200021221")
    r1 (openBits >>> 134) 97 (digits "212102120202121") (digits "012200021")=true := by
  decide +kernel

def r2 := route 18 0xd106c04100d81e50e700d6f9986100ca01250516b7fb0485028913e4c50288b35065004756b27901b1d5384100c3de6885009029dcc5008ff1b52716b8448061100c9a106502a30aea7916cc34f041178f232ca70f2dfbc841
theorem r2_ok : Forward.inspect (digits "021221200212002") (digits "2020122012")
    r2 (openBits >>> 244) 175 (digits "102120202121212") (digits "0121200021221")=true := by
  decide +kernel

def r3 := route 17 0x17bb4ba4c70759f1bc21028baf650701775088610f3463b0a7028bef5461078ec585070ff788c04116ca8b510716e92a9821079a31a4c7028cb4bc2100d109e4c502657dd0a502863830a70016c2d46100300a8507
theorem r3_ok : Forward.inspect (digits "212121210212020") (digits "1212120002122")
    r3 (openBits >>> 392) 282 (digits "021221200212002") (digits "2020122012")=true := by
  decide +kernel

def proofPath : Forward.Track := (r0++(r1++(r2++r3)))

theorem checked : Forward.inspect openClock (digits "1212120002122")
    proofPath openBits 0 pulse (digits "012201212")=true :=
  (Forward.join r0_ok (Forward.join r1_ok (Forward.join r2_ok r3_ok)))

end OpenHigh

end Rule30.Grid.Revisit.ClockRail.Parity.Quint
