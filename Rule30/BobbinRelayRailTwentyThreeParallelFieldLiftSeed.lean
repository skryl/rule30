import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftData

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The unextended pulse satisfies all three initial conditions. Every forbidden window has an already excluded predecessor.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Proof

theorem backStart : Book.start book.back=true := by decide +kernel
theorem frontStart : Book.start book.front=true := by decide +kernel
theorem cleanStart : book.blocked.all Book.avoidStart=true := by decide +kernel

def notAllowed (i : Nat) := book.respects (book.blocked.key i)
def impliesBack (i : Nat) := book.checkBack (book.back.key i)
def impliesFront (i : Nat) := book.checkFront (book.front.key i)

theorem first : verify notAllowed 0 8=true := by decide +kernel
theorem pilot : verify impliesBack 0 8=true := by decide +kernel
theorem early : verify impliesFront 0 8=true := by decide +kernel

end Proof

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
