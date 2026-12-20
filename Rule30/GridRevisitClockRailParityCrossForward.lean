import Rule30.GridRevisitClockRailParityCrossPlate

/-!
Forward certificates. The first record adds 365 ticks on the
original phase. The second is read with 441 ticks of latency,
accounting for 76 ticks of retiming, and adds 99 ticks.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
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

namespace Prefix

def p0 := route 16 0xc8e12465000778869900909c146100c3e4350705d67a80410680191085028913e8c50288b35c65004756b6790273d7c8410281f2eca70015c420410047d0467902a5ad544102657884a70043544041
theorem p0_ok : Forward.inspect (digits "212121210212020") (digits "1202000202")
    p0 (extension >>> 0) 0 (digits "020212121210212") (digits "012200212")=true :=
  by decide +kernel

def p1 := route 16 0x43c36e7902a3fa886107a30db0a5026856a4c7028bc1bc2100d85ce4c500e154d23900df88804100e11990c70048134c6100144cde3900109a8c410047cd1cc7001823d8610014c662790090b11861
theorem p1_ok : Forward.inspect (digits "102120202121212") (digits "222021202")
    p1 (extension >>> 154) 105 (digits "212121210212020") (digits "1202000202")=true :=
  by decide +kernel

def p2 := route 16 0x2883528a505164e10a700486acc6100d85a5d0701b1d5744100c3de288500902990c5008ff1e8a500ca015cc70287f5f4210043c32a7900c14d58610751e560a5078bf4c4c70718728c210288bb1cc5
theorem p2_ok : Forward.inspect (digits "212121021202021") (digits "12202021212")
    p2 (extension >>> 324) 223 (digits "102120202121212") (digits "222021202")=true :=
  by decide +kernel

def p3 := route 12 0x4356dca500d83db4a70017e680610043459107029d8e4c4100d135dd07051186f44106785228c507595490c70798edcc41025d74dc850031c634c5
theorem p3_ok : Forward.inspect (digits "021212121021202") (digits "122120202")
    p3 (extension >>> 444) 308 (digits "212121021202021") (digits "12202021212")=true :=
  by decide +kernel

def path : Forward.Track := (p0++(p1++(p2++p3)))
theorem proof : Forward.inspect sourceClock lead path extension 0 pulse (Turn.lead false)=true :=
  (Forward.join p0_ok (Forward.join p1_ok (Forward.join p2_ok p3_ok)))

end Prefix

namespace Empty

def p0 := route 15 0x4756d2790273d780410281f290a70015c44c4100148e5e7900956f8c410286381ca70032b7d841004a2fe27900993b984100c9d3a4e700486abc6100d866e46500300dd0c70030389861
theorem p0_ok : Forward.inspect (digits "020212121210212") (digits "012200212")
    p0 ((gate false) >>> 0) 426 (digits "212121210212020") (digits "122120202")=true :=
  by decide +kernel

def path : Forward.Track := p0
theorem proof : Forward.inspect pulse (Turn.lead false) path (gate false) 426 gateClock lead=true :=
  p0_ok

end Empty

namespace Full

def p0 := route 15 0x47d0527902a5ad004102657890a70043544c41004756de790273d78c410281f29ca70015c4584100148e627900d85b184100e509a5070288bc3c2100481ee4c7003313882100166db0c5
theorem p0_ok : Forward.inspect (digits "020212121210212") (digits "012201212")
    p0 ((gate true) >>> 0) 426 (digits "212121210212020") (digits "122120202")=true :=
  by decide +kernel

def path : Forward.Track := p0
theorem proof : Forward.inspect pulse (Turn.lead true) path (gate true) 426 gateClock lead=true :=
  p0_ok

end Full

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
