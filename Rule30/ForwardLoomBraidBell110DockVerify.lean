import Rule30.ForwardLoomBraidBell110DockCheck

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Cert
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open Plan.Packed (join)

set_option maxHeartbeats 180000000
set_option maxRecDepth 55000

theorem bottomOK : fence lower 17098 landing 0 11735 panel (samples>>>5798) 314=true := by
  decide +kernel

theorem topOK : fence upper 17522 panel 52415 17521 west (samples>>>12) 5786=true := by
  decide +kernel

theorem commandsOK : check program 17098 11421 landing (samples>>>6112)=true := by
  decide +kernel

end Rule30.ForwardLoom.Braid.Bell110Dock.Cert
