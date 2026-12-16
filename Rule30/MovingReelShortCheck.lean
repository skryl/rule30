import Rule30.MovingReelShortPlan

/-! Kernel checks covering the approach and every return seam. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

theorem launchOK : scan 85 finish 0 releaseOps 1794 931 rise (seam>>>1847)=true := by
  decide +kernel

theorem slotOK : fence CyclicScan.Trip.drive 1794 rise 0 947 socket (seam>>>1831) 16=true := by
  decide +kernel

theorem gatherOK : scan 1816 socket 947 collectOps 2051 1103 origin (seam>>>1675)=true := by
  decide +kernel

theorem settleOK : scan 2051 origin 1103 returnOps 2186 1197 landing (seam>>>1581)=true := by
  decide +kernel

theorem setOK : fence Nine.clock 2186 landing 0 1646 panel (seam>>>1132) 449=true := by
  decide +kernel

theorem flyOK : fence (Nine.pair 1121) 2769 panel 10599 2768 crest (seam>>>10) 1122=true := by
  decide +kernel

theorem journeyOK : scan 2051 origin 1103 travelOps 3708 2140 incoming early=true := by
  decide +kernel

theorem firstOK : scan 2051 origin 1103 initOps 2113 1144 base start=true := by
  decide +kernel

end Short
end Retry
end Rule30.MovingReel
