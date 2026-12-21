import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffWheel

/-!
Clock cycle checked in batches. The first two words recur exactly after 4096 periods. A further 159 steps cover wraparound.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

namespace Duplex.Wheel

def stop : Wheel := ⟨0x11e15b0,0x91e15b0,21,12,4⟩

def past : Wheel := ⟨0x1be7c890,0x13e7c890,4,13,3⟩

theorem slot0 : Batch start 128 ⟨0xbaa15b0,0x3aa15b0,5,0,3⟩ :=
  verify (by decide +kernel)


theorem slot128 : Batch ⟨0xbaa15b0,0x3aa15b0,5,0,3⟩ 128 ⟨0x136e15b0,0xb6e15b0,1,35,10⟩ :=
  verify (by decide +kernel)


theorem slot256 : Batch ⟨0x136e15b0,0xb6e15b0,1,35,10⟩ 128 ⟨0x1c9a15b0,0x149a15b0,3,2,14⟩ :=
  verify (by decide +kernel)


theorem slot384 : Batch ⟨0x1c9a15b0,0x149a15b0,3,2,14⟩ 128 ⟨0x115e15b0,0x195e15b0,11,21,4⟩ :=
  verify (by decide +kernel)


theorem slot512 : Batch ⟨0x115e15b0,0x195e15b0,11,21,4⟩ 128 ⟨0x14ea15b0,0x1cea15b0,8,2,16⟩ :=
  verify (by decide +kernel)


theorem slot640 : Batch ⟨0x14ea15b0,0x1cea15b0,8,2,16⟩ 128 ⟨0x3ae15b0,0x1bae15b0,5,24,0⟩ :=
  verify (by decide +kernel)


theorem slot768 : Batch ⟨0x3ae15b0,0x1bae15b0,5,24,0⟩ 128 ⟨0x7da15b0,0x1fda15b0,1,1,2⟩ :=
  verify (by decide +kernel)


theorem slot896 : Batch ⟨0x7da15b0,0x1fda15b0,1,1,2⟩ 128 ⟨0x171e15b0,0x1f1e15b0,1,1,5⟩ :=
  verify (by decide +kernel)


theorem slot1024 : Batch ⟨0x171e15b0,0x1f1e15b0,1,1,5⟩ 128 ⟨0x1daa15b0,0x15aa15b0,1,18,3⟩ :=
  verify (by decide +kernel)


theorem slot1152 : Batch ⟨0x1daa15b0,0x15aa15b0,1,18,3⟩ 128 ⟨0x1d6e15b0,0x156e15b0,2,29,1⟩ :=
  verify (by decide +kernel)


theorem slot1280 : Batch ⟨0x1d6e15b0,0x156e15b0,2,29,1⟩ 128 ⟨0xe9a15b0,0x169a15b0,27,8,18⟩ :=
  verify (by decide +kernel)


theorem slot1408 : Batch ⟨0xe9a15b0,0x169a15b0,27,8,18⟩ 128 ⟨0x35e15b0,0x1b5e15b0,1,10,5⟩ :=
  verify (by decide +kernel)


theorem slot1536 : Batch ⟨0x35e15b0,0x1b5e15b0,1,10,5⟩ 128 ⟨0xeea15b0,0x6ea15b0,2,3,4⟩ :=
  verify (by decide +kernel)


theorem slot1664 : Batch ⟨0xeea15b0,0x6ea15b0,2,3,4⟩ 128 ⟨0x5ae15b0,0xdae15b0,28,21,11⟩ :=
  verify (by decide +kernel)


theorem slot1792 : Batch ⟨0x5ae15b0,0xdae15b0,28,21,11⟩ 128 ⟨0x1dda15b0,0x15da15b0,0,11,1⟩ :=
  verify (by decide +kernel)


theorem slot1920 : Batch ⟨0x1dda15b0,0x15da15b0,0,11,1⟩ 128 ⟨0x111e15b0,0x191e15b0,10,2,18⟩ :=
  verify (by decide +kernel)


theorem slot2048 : Batch ⟨0x111e15b0,0x191e15b0,10,2,18⟩ 128 ⟨0x1baa15b0,0x13aa15b0,4,4,2⟩ :=
  verify (by decide +kernel)


theorem slot2176 : Batch ⟨0x1baa15b0,0x13aa15b0,4,4,2⟩ 128 ⟨0x36e15b0,0x1b6e15b0,10,0,6⟩ :=
  verify (by decide +kernel)


theorem slot2304 : Batch ⟨0x36e15b0,0x1b6e15b0,10,0,6⟩ 128 ⟨0xc9a15b0,0x49a15b0,5,3,5⟩ :=
  verify (by decide +kernel)


theorem slot2432 : Batch ⟨0xc9a15b0,0x49a15b0,5,3,5⟩ 128 ⟨0x15e15b0,0x95e15b0,24,6,9⟩ :=
  verify (by decide +kernel)


theorem slot2560 : Batch ⟨0x15e15b0,0x95e15b0,24,6,9⟩ 128 ⟨0x4ea15b0,0xcea15b0,21,1,0⟩ :=
  verify (by decide +kernel)


theorem slot2688 : Batch ⟨0x4ea15b0,0xcea15b0,21,1,0⟩ 128 ⟨0x13ae15b0,0xbae15b0,0,6,1⟩ :=
  verify (by decide +kernel)


theorem slot2816 : Batch ⟨0x13ae15b0,0xbae15b0,0,6,1⟩ 128 ⟨0x17da15b0,0xfda15b0,7,14,0⟩ :=
  verify (by decide +kernel)


theorem slot2944 : Batch ⟨0x17da15b0,0xfda15b0,7,14,0⟩ 128 ⟨0x71e15b0,0xf1e15b0,5,6,9⟩ :=
  verify (by decide +kernel)


theorem slot3072 : Batch ⟨0x71e15b0,0xf1e15b0,5,6,9⟩ 128 ⟨0xdaa15b0,0x5aa15b0,7,5,1⟩ :=
  verify (by decide +kernel)


theorem slot3200 : Batch ⟨0xdaa15b0,0x5aa15b0,7,5,1⟩ 128 ⟨0xd6e15b0,0x56e15b0,6,3,13⟩ :=
  verify (by decide +kernel)


theorem slot3328 : Batch ⟨0xd6e15b0,0x56e15b0,6,3,13⟩ 128 ⟨0x1e9a15b0,0x69a15b0,20,10,12⟩ :=
  verify (by decide +kernel)


theorem slot3456 : Batch ⟨0x1e9a15b0,0x69a15b0,20,10,12⟩ 128 ⟨0x135e15b0,0xb5e15b0,2,3,0⟩ :=
  verify (by decide +kernel)


theorem slot3584 : Batch ⟨0x135e15b0,0xb5e15b0,2,3,0⟩ 128 ⟨0x1eea15b0,0x16ea15b0,9,10,31⟩ :=
  verify (by decide +kernel)


theorem slot3712 : Batch ⟨0x1eea15b0,0x16ea15b0,9,10,31⟩ 128 ⟨0x15ae15b0,0x1dae15b0,7,6,2⟩ :=
  verify (by decide +kernel)


theorem slot3840 : Batch ⟨0x15ae15b0,0x1dae15b0,7,6,2⟩ 128 ⟨0xdda15b0,0x5da15b0,1,6,8⟩ :=
  verify (by decide +kernel)


theorem slot3968 : Batch ⟨0xdda15b0,0x5da15b0,1,6,8⟩ 128 stop :=
  verify (by decide +kernel)


theorem slot4096 : Batch stop 159 past :=
  verify (by decide +kernel)


theorem covered : Batch start 4096 stop :=

  (((((slot0.thenDo slot128).thenDo (slot256.thenDo slot384)).thenDo ((slot512.thenDo slot640).thenDo (slot768.thenDo slot896))).thenDo (((slot1024.thenDo slot1152).thenDo (slot1280.thenDo slot1408)).thenDo ((slot1536.thenDo slot1664).thenDo (slot1792.thenDo slot1920)))).thenDo ((((slot2048.thenDo slot2176).thenDo (slot2304.thenDo slot2432)).thenDo ((slot2560.thenDo slot2688).thenDo (slot2816.thenDo slot2944))).thenDo (((slot3072.thenDo slot3200).thenDo (slot3328.thenDo slot3456)).thenDo ((slot3584.thenDo slot3712).thenDo (slot3840.thenDo slot3968)))))

theorem checked : Batch start 4255 past := covered.thenDo slot4096

end Duplex.Wheel

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
