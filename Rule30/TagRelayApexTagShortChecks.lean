import Rule30.TagRelayApexTagShortData
import Rule30.TagRelayApexTagWest

/-! The two late strips have known eastern pairs and a known final word. The independent probes cover the intervening portion of the receiver and the final landing. -/
namespace Rule30.TagRelay.Apex.Tag.Short
open HiddenTile
open Holly.Home.Sixteen (Nibble Ready)
open Ruler (frame)
open Fir (view)
open Packet (Has evolve)
open ForwardLoom.Braid.Bell110Dock.Cert (fenced fence probe)
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

def payload (b : Bool) := if b then printWest else cutWest

theorem laneProof : fence (Receiver.pair plan 1347) 1348 (reader.calm >>> 311)
    13623 1347 inbound lane 1347=true := by decide +kernel

theorem faceProof : probe 311 reader.calm face 311=true ∧
    face.testBit 311=(evolve reader.calm 311).testBit 0 := by decide +kernel

theorem receiptProof (b : Bool) : fence reader.clock 1049 (payload b >>> 388)
    312 1048 (receive b) (receipt b) 1048=true := by decide +revert +kernel

theorem finishProof (b : Bool) : probe 388 (payload b) finish 388=true :=
  by decide +revert +kernel

end Rule30.TagRelay.Apex.Tag.Short
