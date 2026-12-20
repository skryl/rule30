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


namespace ShutLow

def r0 := route 15 0x47d00679078eea9441025b8134a70288b98041003bf292790288b9a04102a562c48500ccd7acc505163c9c65009712ee790244a508410759ff31070feb6a542117bb4b84c70759f1c021
theorem r0_ok : Forward.inspect (digits "212020212121210") (digits "012201212")
    r0 (shutBits >>> 0) 3 (digits "020212121210212") (digits "21200212212")=true := by
  decide +kernel

def proofPath : Forward.Track := r0

theorem checked : Forward.inspect shutClock (digits "012201212")
    proofPath shutBits 3 pulse (digits "21200212212")=true :=
  r0_ok

end ShutLow

namespace ShutHigh

def r0 := route 15 0x4756867907dbcd944107e9e8b4a702af2b004101af911279160e5ca04116b7fb448516ceee2cc516ce8d9c6502ae6eee790ff788884116ca8b310716e92ad421079a3184c7004c0e4021
theorem r0_ok : Forward.inspect (digits "212020212121210") (digits "012200212")
    r0 (shutBits >>> 0) 3 (digits "020212121210212") (digits "22201220")=true := by
  decide +kernel

def proofPath : Forward.Track := r0

theorem checked : Forward.inspect shutClock (digits "012200212")
    proofPath shutBits 3 pulse (digits "22201220")=true :=
  r0_ok

end ShutHigh

end Rule30.Grid.Revisit.ClockRail.Parity.Quint
