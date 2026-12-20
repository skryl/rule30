import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityRun

/-!
A 52-ray register that decrements on every visit until the actual
contact. The two western rays store the high and low bit. The other
50 alternate the trit phase. The phase can disagree with the stored
low bit, as happens after a single-cell intervention.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
open Packet (Has trit agree evolve)
open Weighted (chunk)
open Ruler (frame)
set_option maxHeartbeats 7600000
set_option maxRecDepth 8900

abbrev Pair := Bool × Bool
def val (s : Pair) := 2*s.1.toNat+s.2.toNat
def dec (s : Pair) : Pair := (s.1 ^^ !s.2,!s.2)
def neg (s : Pair) : Pair := (s.1 ^^ s.2,s.2)
def runFrom (s : Pair) : Nat → Pair
  | 0 => s
  | k+1 => dec (runFrom s k)
def axis (p : Bool) := (if p then 0x4ce4a6bae999 else 0x4ce4a6baff14) / 2
def pack (a : Bool) (s : Pair) := 4*axis a+2*s.2.toNat+s.1.toNat
def back (a : Bool) (s : Pair) := 64*(2*(s.1 ^^ (a && s.2)).toNat+a.toNat)
def roll (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => evolve (Plan.Packed.join 1 52 (roll v k) (clock (6+k))) 1 % (2^52)
def trace := 0x5b3301c10940c90fc6674cd1b6363a65f4bb1c267f582790965b3053a33a19890f257ee747b6361d02c8dec82672db064c695b3337519ba1c90fcf69e507c63639e6683fb8267fc093c12b5b307741107bc90f2d3cae8e26361e21b1b068267253bb25385b3301f217fec90fc66c0e40e6363a66f548a0267f58cbce5b5b3053991c2f490f2571eb0ab6361d01d679882672dbea9bd45b3337765324490fcf626b86163639e4196640267fc02cbe9f5b3077761e4b490f2d328aa096361e233de44c2672535b21715b3301c0e7ea490fc667222f56363a65e31d98267f582088355b3053a27249490f257ea55a56361d02d69f802672db0391b55b33375040a6c90fcf69b2d3d63639e674719c267fc0946c665b3077409d31890f2d3cfff246361e21a84900267253bc39ce5b3301f32394090fc66c5a79c6363a66ec631c267f58ceb4675b305398988e890f2571aa9ab6361d01c85fd82672dbee68115b3337771524090fcf623b51a63639e40c2530267fc02845715b307777bc3b490f2d32eaca96361e2322f0e82672535d74cc5b3301c10ad6090fc6674c32e6363a65f483ac267f58279e715b3053a33883890f257ee7d276361d02c8e5742672db0643cc5b333751991c090fcf69e5c3763639e66814a4267fc093cbf95b30774112bf090f2d3cae1636361e21b19d44267253bb2b115b3301f21509090fc66c0e83d6363a66f575ac267f58cbc5945b3053991f6cc90f2571ebbb06361d01d646382672dbea96735b3337765023490fcf626b53d63639e4194e00267fc02cb6785b3077761cd5090f2d328a4776361e233dd4242672535b2d2b5b3301c0e485090fc6672298b6363a65e32010267f582084f75b3053a270e4090f257ea5f986361d02d6a5282672db039d945b3337504317490fcf69b234563639e6744dc0267fc09466615b3077409e1cc90f2d3cff5c06361e21a86ec8267253bc35055b3301f32111090fc66c5aeb46363a66ec5aec267f58cebd5c5b3053989a92890f2571aa5cc6361d01c87f002672dbee63fd5b33377717c0090fcf623baf263639e40c1944267fc02848475b307777be34c90f2d32ea3496361e2322d6e42672535d7f8a
def lowTrace (e : Bool) := if e then 0x99238156f4a1f06e53cde8927e72927987c32f520c412c22c5a05df0ba879237cc76d403a1f4a53b0698bdc72b27c72cd2967a075914797790f508a5efd2c762 else 0x32882ef84a5a1b90b863437880c869862c6d81adb3fec2dc3a5ab60f053d78d967dd7bad1f0f4ec5ed36162dd59d3cd37938d4f8e6ab97896f0fe35a50682d8c
def turn (e : Bool) (k : Nat) :=
  4*((trace >>> (50*(k%128))) % (2^50)) + ((lowTrace e >>> (2*(k%256))) % 4)

theorem check : ∀e : Bool,∀k : Fin 256,roll (turn e k.val) 96=turn e (k.val+1) :=
  by decide +kernel

theorem returns (e : Bool) (k : Nat) : roll (turn e k) 96=turn e (k+1) := by
  have h := check e ⟨k%256,by omega⟩
  simpa only [turn,Nat.mod_mod,show k%256%128=k%128 by omega,
    show (k%256+1)%128=(k+1)%128 by omega,show (k%256+1)%256=(k+1)%256 by omega] using h

theorem alignment (a : Bool) (s : Pair) :
    let w := turn (a ^^ s.2)
    w (back a s)=pack a s ∧ w (back a s+64)=pack (!a) (dec s) := by
  have g : ∀a h p : Bool,
      turn (a ^^ p) (back a (h,p))=pack a (h,p) ∧
      turn (a ^^ p) (back a (h,p)+64)=pack (!a) (dec (h,p)) := by decide +kernel
  exact g a s.1 s.2

theorem arithmetic (s : Pair) :
    val (dec s)=(val s+3)%4 ∧ val (neg s)=(4-val s)%4 := by
  rcases s with ⟨h,p⟩
  cases h <;> cases p <;> decide

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
