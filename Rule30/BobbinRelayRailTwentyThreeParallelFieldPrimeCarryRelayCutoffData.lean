import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffRead

/-!
Three fields, each listed in order of increasing quiet preparation.
The first field shown here couples a threshold to one subsequent write.
The isolated field has a literal zero beside its one-ray decision.
The widest field supports any cutoff through 32.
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

def coupled : Terminal := ⟨24,8,2,fun i =>
  (#[
    0x1d7d50,0x1dc530,0xe1fc10,0xb48d70,0x86d150,0xab1130,0x4be010,0xec7170,
    0x26f550,0xb37d30,0xe18410,0x5a1570,0x1e3950,0xc92930,0x18b810,0x75a970,
    0x8e9d50,0x732530,0x511c10,0x7ced70,0x8f3150,0xdeb130,0xa0010
  ])[i]?.getD 0⟩

def isolated : Terminal := ⟨27,6,3,fun i =>
  (#[
    0x37ed87a,0x4da618e,0x1114f52,0x41522b6,0xb4c41a,0x652322e,0x3731e72,0x73e4456,
    0x5ac1b7a,0x336808e,0x7b7ea52,0x75f55b6,0x4d2d1a,0x86972e,0x2f71d72,0x6eb8756,
    0x6b3fe7a,0x66b178e,0x3b6f152,0x4b938b6
  ])[i]?.getD 0⟩

def wide : Terminal := ⟨28,1,2,fun i =>
  (#[
    0x8830c82,0x478f626,0x1e0166a,0x874305e,0x9c959e2,0xdfbb986,0x69943ca,0xbe4e9be,
    0xd8ae682,0xaa7426,0x1902c6a,0xa5a465e,0x780f7e2,0x39f4f86,0xfdf49ca,0x42dbbe,
    0xc03e082,0x8650226,0x4088a6a,0xdc8bc5e,0xb920de2,0x5a37586,0x2fc7fca,0x76545be,
    0x42ae282,0x61d5826,0x6eb286a,0xf2a325e,0x4f6bbe2,0x3cf5b86,0x619adca,0x3154fbe,
    0x889fc82,0x2efe626,0x53e666a
  ])[i]?.getD 0⟩


def alone (b : Bool) (w : Nat) := (w.testBit 27 == b)
def control (b : Bool) (w : Nat) := (!w.testBit 25) && (w.testBit 26 == b)
def pair (b : Bool) (w : Nat) :=
  w.testBit 23 && ((w.testBit 21 || w.testBit 22) == !b)

theorem wide_ok : wide.check 32 alone=true := by decide +kernel
theorem isolated_ok : isolated.check 16 control=true := by decide +kernel
theorem coupled_ok : coupled.check 20 pair=true := by decide +kernel

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
