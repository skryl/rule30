import Rule30.GridRevisitClockRailParityCrossDrainStock

/-!
The extended front advances by 701 ticks.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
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

def p2 := Proof.route 14 0x26578aca70043544841004756ee790273d788410281f2b0a70015c454410047d0067902a5ad1441026578b4a7004354004100475692790273d7a0410281f2c4a70015c40c41
theorem p2_ok : Forward.inspect (digits "212102120202121") (digits "02021212202")
    p2 (stock >>> 294) 196 (digits "202121212102120") (digits "012201212")=true :=
  by decide +kernel

def p3 := Proof.route 14 0x4756de790273d78c410281f29ca70015c458410047d0627902a5ad1841026578a4a70043543c41004756e6790273d7f4410281f2a8a70015c438410047d06a7902a5ad7041
theorem p3_ok : Forward.inspect (digits "021212121021202") (digits "012200212")
    p3 (stock >>> 432) 287 (digits "212102120202121") (digits "02021212202")=true :=
  by decide +kernel

def p4 := Proof.route 14 0x144cea3900109af0410047cd2cc7001823c8610014c66e790090b1086100c8e13065000778a69900909c4c6100c3e45d0705d67af441068019288502891390c50288b36865
theorem p4_ok : Forward.inspect (digits "121021202021212") (digits "12202021")
    p4 (stock >>> 588) 392 (digits "021212121021202") (digits "012200212")=true :=
  by decide +kernel

def p5 := Proof.route 14 0x751e56ca5078bf4e0c7071872f0210288bb2cc50043c31e7902a3fac06107a30dd0a5026856b0c7028bc1d42100d85c84c500e154e63900df88f44100e119a8c70048133861
theorem p5_ok : Forward.inspect (digits "102120202121212") (digits "121200202012")
    p5 (stock >>> 730) 491 (digits "121021202021212") (digits "12202021")=true :=
  by decide +kernel

def p6 := Proof.route 14 0x25d74e8850031c65cc502883534a505164e28a700486ab86100d85a690701b1d5144100c3de3485009029a8c5008ff190a500ca0168c70287f594210043c3367900c14d4861
theorem p6_ok : Forward.inspect (digits "121021202021212") (digits "02002020202")
    p6 (stock >>> 854) 577 (digits "102120202121212") (digits "121200202012")=true :=
  by decide +kernel

def p7 := Proof.route 10 0x4356e8a500d83ddca70017e6f461004345a907029d8e384100d135e907051186944106785234c5075954a8c70798edb841
theorem p7_ok : Forward.inspect (digits "121021202021212") (digits "122120202")
    p7 (stock >>> 962) 654 (digits "121021202021212") (digits "02002020202")=true :=
  by decide +kernel

def path : Forward.Track := (p0++(p1++(p2++(p3++(p4++(p5++(p6++p7)))))))
theorem proof : Forward.inspect source lead path stock 0 pulse (Turn.lead false)=true :=
  (Forward.join p0_ok (Forward.join p1_ok (Forward.join p2_ok (Forward.join p3_ok (Forward.join p4_ok (Forward.join p5_ok (Forward.join p6_ok p7_ok)))))))

end AheadPath

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
