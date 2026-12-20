import Rule30.GridRevisitClockRailParityCrossDrainBits

/-!
Exact higher front through the zero branch.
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


namespace ZeroFront

def p0 := Proof.route 14 0xe24841000046ec8500004961470017e2f041001004acc50007419ca500303b6cc700166ca02100080244c50007f62e7900486abc6100d866e46500300dd0c70030389861
theorem p0_ok : Forward.inspect (digits "120020212212002") (digits "20212")
    p0 ((bits false) >>> 0) 786 (digits "212121210212020") (digits "122120202")=true :=
  by decide +kernel

def p1 := Proof.route 14 0x7f421000002a8c50000021239000002a041000001c679000017d4410000108485000005e4c5000011506500001832790000e23841000046e8a700001794410000183679
theorem p1_ok : Forward.inspect (digits "120021200202122") (digits "02")
    p1 ((bits false) >>> 104) 862 (digits "120020212212002") (digits "20212")=true :=
  by decide +kernel

def p2 := Proof.route 14 0x29441000001b4c700000280610000021239000002a041000001c4c70000028c610000021e39000002c041000001d0c7000002986100000826990000e4cc2100004bdcc7
theorem p2_ok : Forward.inspect (digits "200202122120021") (digits "2")
    p2 ((bits false) >>> 264) 969 (digits "120021200202122") (digits "02")=true :=
  by decide +kernel

def p3 := Proof.route 14 0x17e8c500004bdca500004bb4c7000007802100000290c50000026a39000002f041000001acc7000002c8610000026e390000028841000001b0c7000002d4610000020639
theorem p3_ok : Forward.inspect (digits "121021202021212") (digits "202")
    p3 ((bits false) >>> 402) 1063 (digits "200202122120021") (digits "2")=true :=
  by decide +kernel

def p4 := Proof.route 14 0x17b8410000066a79000032f04100002bac850000179cc500004beca500004be0c7000007f021000008acc50000159e39000017c0410000065279000032804100002b9085
theorem p4_ok : Forward.inspect (digits "021200202122120") (digits "202")
    p4 ((bits false) >>> 546) 1160 (digits "121021202021212") (digits "202")=true :=
  by decide +kernel

def p5 := Proof.route 14 0x17e6a8850002c810c50007ece8650000e2dcc70000197461000015aa39000017d84100001862790000e21841000046a4a7000017bc4100001866790000e27441000046a8a7
theorem p5_ok : Forward.inspect (digits "212121021202021") (digits "02001212")
    p5 ((bits false) >>> 686) 1255 (digits "021200202122120") (digits "202")=true :=
  by decide +kernel

def p6 := Proof.route 14 0x47adb507028569802100303b10c700073ccc210007f65cc50005843639000800c84100046b6e7900481308410017d9308500085aa4c500480c846500019266790010cf7441
theorem p6_ok : Forward.inspect (digits "021202021212121") (digits "020001212")
    p6 ((bits false) >>> 830) 1350 (digits "212121021202021") (digits "02001212")=true :=
  by decide +kernel

def p7 := Proof.route 14 0x2a5ad1441026578b4a7004354004100e11c927907dbcda04107e9e8c4a702af2b0c4101af911e7905632640410719df508500d11d30c500d947a4650007bd86790043469441
theorem p7_ok : Forward.inspect (digits "200202122120021") (digits "20212212122")
    p7 ((bits false) >>> 972) 1446 (digits "021202021212121") (digits "020001212")=true :=
  by decide +kernel

def p8 := Proof.route 14 0x326d68a70007f79441000778b69900909c486100c3e46d0705d67aa0410680194485028913acc50288b31c65004756ee790273d788410281f2b0a70015c454410047d00679
theorem p8_ok : Forward.inspect (digits "121021202021212") (digits "020201220")
    p8 ((bits false) >>> 1110) 1538 (digits "200202122120021") (digits "20212212122")=true :=
  by decide +kernel

def p9 := Proof.route 14 0x2a5ad3841026578e8a7004354144100e11cb67907dbcdc84107e9e8eca702af2b204101af91467905632654410719df048500d11d64c5079b3b506500148e327900d7683841
theorem p9_ok : Forward.inspect (digits "021200202122120") (digits "20212212122")
    p9 ((bits false) >>> 1254) 1638 (digits "121021202021212") (digits "020201220")=true :=
  by decide +kernel

def p10 := Proof.route 5 0x4756ae790273d7bc410281f2e4a70015c408410047d03279
theorem p10_ok : Forward.inspect (digits "212102120202121") (digits "012200212")
    p10 ((bits false) >>> 1392) 1730 (digits "021200202122120") (digits "20212212122")=true :=
  by decide +kernel

def path : Forward.Track := (p0++(p1++(p2++(p3++(p4++(p5++(p6++(p7++(p8++(p9++p10))))))))))
theorem proof : Forward.inspect terminal (Turn.lead false) path (bits false) 786 gateClock lead=true :=
  (Forward.join p0_ok (Forward.join p1_ok (Forward.join p2_ok (Forward.join p3_ok (Forward.join p4_ok (Forward.join p5_ok (Forward.join p6_ok (Forward.join p7_ok (Forward.join p8_ok (Forward.join p9_ok p10_ok))))))))))

end ZeroFront

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
