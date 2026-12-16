import Rule30.WatchHeadCanalSoloArmedHistory

/-! Three adjacent input choices. One bit changes in the finite
initial suffix. The detector is the same for all three. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

open Plan.Packed (join)

def seed := 0xb8966d2622082749ab922548e331f0a5998b510484705e27b39406669ae540e2a9c7f2a
def other := seed ^^^ (1 <<< 100)
def earlySeed := seed ^^^ (1 <<< 87)
def contact := join 1 32 B 28

theorem lastLive : valid 39 contact 284 seed 18=true := by decide +kernel
theorem earlyYes : valid 32 C 284 earlySeed 15=true := by decide +kernel
theorem longer : valid 32 closed 284 other 21=true := by decide +kernel
theorem still : valid 34 (join 1 32 B 2) 284 other 18=true := by decide +kernel
theorem sameStart : Packet.agree 87 seed earlySeed=true ∧
    Packet.agree 100 seed other=true := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
