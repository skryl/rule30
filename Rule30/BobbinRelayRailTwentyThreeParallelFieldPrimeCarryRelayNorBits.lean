import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorWalk
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayStation

/-!
Exclude false reports on the whole trajectory before the first command.
Every certificate uses one record and the common latch of the next,
so no restriction is imposed on later data bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Nor.Detector
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d : Bool}

def bytes (d : Bool) : Nat :=
  if d then 0xf8bc62ea3e2ea3e2f18bc62ea3e2f18ba8f8a3e28f8a3e28f8a3e2ea3e28f8bc62ea3e2ea3e2f18ba8f8a3e2ea3e2ea3e2f18ba8f8a3e28f8a3e2f18ba8f8a3e28f8ba8f8a3e2f18ba8f8bc62ea3e2ea3e2ea3e2f18ba8f8ba8f8bc62ea3e2ea3e28f8bc62ea3e2f18ba8f8bc62ea3e2ea3e2f18ba8f8a3e2f18ba8f8a3e28f8bc62ea3e28f8a3e28f8bc62ea3e2ea3e2f18bc62ea3e2f18ba8f8a3e28f8a3e28f8a3e2ea3e28
  else 0xf8bc62ea3e2ea3e2f18bc62ea3e2f18ba8f8a3e28f8a3e28f8a3e2ea3e28f8bc62ea3e2ea3e2f18ba8f8a3e2ea3e2ea3e2f18ba8f8a3e28f8a3e2f18ba8f8a3e28f8ba8f8a3e2f18ba8f8bc62ea3e2ea3e2ea3e2f18ba8f8ba8f8bc62ea3e2ea3e28f8ba8f8a3e2f18ba8f8bc62ea3e2ea3e2f18ba8f8a3e2f18ba8f8a3e28f8bc62ea3e28f8a3e28f8bc62ea3e2ea3e2f18bc62ea3e2f18ba8f8a3e28f8a3e28f8a3e2ea3e28

def idle (d : Bool) :=
  Monitor.scan 1332 (bytes d) 324 (Horizon.encode (stack 27).reverse) 215 1092

def edge (d : Bool) :=
  Monitor.scan 1332 (bytes d) 324 (Horizon.encode (stack 27).reverse) (215+324) 768

def partialScan (d : Bool) (r : Fin 91) :=
  Monitor.scan 1332 (bytes d) 144 (Horizon.encode (stack 12).reverse) (215+12*r.val) 12

def live (b d : Bool) :=
  Monitor.scan 1332 (bytes d) (prolonged (!b)).length (Horizon.encode (prolonged (!b))) 215
    (if b then 168 else 455)

def late (d : Bool) :=
  Monitor.scan 504 (bytes d >>> 240) (pattern 3).length (Horizon.encode (pattern 3)) 143 287

theorem clear : ∀d,idle d=true := by decide +kernel
theorem shifted : ∀d,edge d=true := by decide +kernel
theorem initialChecks : ∀d r,partialScan d r=true := by decide +kernel
theorem active : ∀b d,live b d=true := by decide +kernel
theorem second : ∀d,late d=true := by decide +kernel

theorem captured : ∀d,∀j : Fin 1332,
    tape (record d++latch) Switch.zero j.val=(bytes d).testBit j.val := by decide +kernel

theorem window (h : drop x n=stream a i) :
    Window x n 1332 (bytes (a i)).testBit := by
  rw [advance a i,supply a (i+1),←tape_append] at h
  intro j l
  exact (congrFun h j).trans ((Prime.early _ _ Switch.zero j (by
    rw [span_append,size];exact l)).trans (captured (a i) ⟨j,l⟩))

end Field.Pair.Prime.SixPulse.Command.Nor.Detector

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
