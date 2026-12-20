import Rule30.GridRevisitClockRailParityCrossPassBits

/-!
Exact higher front through the zero branch.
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


namespace ZeroFront

def p0 := Proof.route 14 0x1922a790010cf58410017e6e0850005a144c5001902ac650001d59ca50000cdec850000e3e0c50001ca46990047d2544100107e04c500d866e46500300dd0c70030389861
theorem p0_ok : Forward.inspect (digits "212121021202021") (digits "012200")
    p0 ((bits false) >>> 0) 606 (digits "212121210212020") (digits "122120202")=true :=
  by decide +kernel

def p1 := Proof.route 14 0x23639000002c841000001ecc7000002a0610000024639000002d44100000184c7000005c06100001a52990000a100410000d490c500018fe927001822946100480cb465
theorem p1_ok : Forward.inspect (digits "021202021212121") (digits "1")
    p1 ((bits false) >>> 128) 695 (digits "212121021202021") (digits "012200")=true :=
  by decide +kernel

def p2 := Proof.route 14 0x79421000002b4c50000022a39000002d841000001e0c7000002f0610000022e39000002bc41000001e4c700000288610000023239000002b841000001e8c70000029461
theorem p2_ok : Forward.inspect (digits "200202122120021") (digits "02")
    p2 ((bits false) >>> 268) 794 (digits "021202021212121") (digits "1")=true :=
  by decide +kernel

def p3 := Proof.route 14 0x2be085000017c4c500004baca500004b9cc7000007d821000008e0c5000015c639000017d4410000060679000032944100002bb485000017a8c500004b90a500004be8c7
theorem p3_ok : Forward.inspect (digits "121212102120202") (digits "0200")
    p3 ((bits false) >>> 404) 885 (digits "200202122120021") (digits "02")=true :=
  by decide +kernel

def p4 := Proof.route 14 0x10cf58410017e6e0850002c844c50007ecac650000e29cc70000195861000015e239000017984100001826790000e24c41000046dca7000017f4410000062a79000032d841
theorem p4_ok : Forward.inspect (digits "212002120020212") (digits "20201220")
    p4 ((bits false) >>> 534) 974 (digits "121212102120202") (digits "0200")=true :=
  by decide +kernel

def p5 := Proof.route 14 0x4346c8410047aded07028569a02100303b44c700073c8c210007f61cc50005846e39000800884100046b327900481338410017d9688500085adcc500480cb4650001922a79
theorem p5_ok : Forward.inspect (digits "120020212212002") (digits "202020202")
    p5 ((bits false) >>> 672) 1066 (digits "212002120020212") (digits "20201220")=true :=
  by decide +kernel

def p6 := Proof.route 14 0x47d0367902a5ad4841026578eca7004354204100e11cc67907dbcdd44107e9e884a702af2b404101af91527905632600410719df108500d11d68c500d947dc650007bdb679
theorem p6_ok : Forward.inspect (digits "021202021212121") (digits "012201212")
    p6 ((bits false) >>> 814) 1162 (digits "120020212212002") (digits "202020202")=true :=
  by decide +kernel

def p7 := Proof.route 4 0x4756b2790273d7b8410281f2e8a70015c41441
theorem p7_ok : Forward.inspect (digits "210212020212121") (digits "012200212")
    p7 ((bits false) >>> 976) 1271 (digits "021202021212121") (digits "012201212")=true :=
  by decide +kernel

def path : Forward.Track := (p0++(p1++(p2++(p3++(p4++(p5++(p6++p7)))))))
theorem proof : Forward.inspect terminal (Turn.lead false) path (bits false) 606 gateClock lead=true :=
  (Forward.join p0_ok (Forward.join p1_ok (Forward.join p2_ok (Forward.join p3_ok (Forward.join p4_ok (Forward.join p5_ok (Forward.join p6_ok p7_ok)))))))

end ZeroFront

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
