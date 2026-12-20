import Rule30.GridRevisitClockRailParityCrossPassStock

/-!
The extended front advances by 533 ticks.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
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


namespace AheadPath

def p0 := Proof.route 14 0x281f2e4a70015c408410047d0327902a5ad3841026578e8a70043541441004756b6790273d7c8410281f2eca70015c420410047d0467902a5ad544102657884a70043544041
theorem p0_ok : Forward.inspect (digits "121210212020212") (digits "02021200212")
    p0 (stock >>> 0) 0 (digits "020212121210212") (digits "012200212")=true :=
  by decide +kernel

def p1 := Proof.route 14 0x47d01e7902a5ad4041026578d0a70043541841004756a6790273d7cc410281f2dca70015c474410047d02a7902a5ad5841026578e0a70043547041004756ae790273d7bc41
theorem p1_ok : Forward.inspect (digits "202121212102120") (digits "012201212")
    p1 (stock >>> 138) 91 (digits "121210212020212") (digits "02021200212")=true :=
  by decide +kernel

def p2 := Proof.route 14 0x14c62e790090b13c6100c8e16465000778d29900909c006100c3e4110705d67acc410680195c85028913b4c50288b3286500475692790273d7a0410281f2c4a70015c40c41
theorem p2_ok : Forward.inspect (digits "212102120202121") (digits "12202121")
    p2 (stock >>> 294) 196 (digits "202121212102120") (digits "012201212")=true :=
  by decide +kernel

def p3 := Proof.route 14 0x43c3467902a3fad46107a30d84a5026856e4c7028bc1882100d85cb0c500e154a63900df88cc4100e119dcc7004813746100144caa3900109ad8410047cd60c7001823f061
theorem p3_ok : Forward.inspect (digits "120202121212102") (digits "222021202")
    p3 (stock >>> 436) 295 (digits "212102120202121") (digits "12202121")=true :=
  by decide +kernel

def p4 := Proof.route 14 0x486af46100d85a290701b1d5384100c3de6885009029dcc5008ff1b4a500ca0128c70287f5b8210043c36a7900c14d70610751e52ca5078bf49cc7071872d8210288bb60c5
theorem p4_ok : Forward.inspect (digits "120021200202122") (digits "020212212")
    p4 (stock >>> 576) 391 (digits "120202121212102") (digits "222021202")=true :=
  by decide +kernel

def p5 := Proof.route 14 0x4356a8a500d83d90a70017e6cc61004345dd07029d8e744100d135a907051186b84106785268c5075954dcc70798edf441025d74a8850031c610c502883568a505164e5ca7
theorem p5_ok : Forward.inspect (digits "212121021202021") (digits "122120202")
    p5 (stock >>> 680) 466 (digits "120021200202122") (digits "020212212")=true :=
  by decide +kernel

def path : Forward.Track := (p0++(p1++(p2++(p3++(p4++p5)))))
theorem proof : Forward.inspect source lead path stock 0 pulse (Turn.lead false)=true :=
  (Forward.join p0_ok (Forward.join p1_ok (Forward.join p2_ok (Forward.join p3_ok (Forward.join p4_ok p5_ok)))))

end AheadPath

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
