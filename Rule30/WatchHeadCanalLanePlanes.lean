import Rule30.WatchHeadCanalLane

/-! Check 36,864 ordinary updates simultaneously by storing time in
bit positions. The two carrier columns repeat every eighteen steps.
The XOR prefix computation only proposes the remaining histories.
Acceptance requires the exact local equation at all sites and ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
set_option exponentiation.threshold 40000
set_option maxHeartbeats 4000000
set_option Elab.async false

def span : Nat := 36864

def copies (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => let p := copies z k; p ||| (p <<< (18*2^k))

def partials (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => let p := partials z k; (p ^^^ (p <<< (2^k)))%2^(span+1)

def pair (z : Nat) : Nat → Nat × Nat
  | 0 => (copies 0x2d554 11,copies 0x3356a 11)
  | k+1 =>
    let v := pair z k
    (partials ((((v.1 ||| v.2) <<< 1) ||| (z.testBit (20-k)).toNat)) 16,v.1)

def column (z i : Nat) := if i=22 then (pair z 0).2 else (pair z (21-i)).1

abbrev valid (z : Nat) :=
  ∀ i : Fin 21, let a := column z i.val
  a.testBit 0=z.testBit i.val ∧
    (a >>> 1)%2^span=(a ^^^ (column z (i.val+1) ||| column z (i.val+2)))%2^span

abbrev seen (z t w : Nat) := ∀ i : Fin 21, (column z i.val).testBit t=w.testBit i.val

theorem sound : valid seed := by decide +kernel

theorem points :
    seen seed 18 0xc32b ∧ seen seed 36 0xddd58 ∧ seen seed 288 0xece5f ∧
    seen seed 2304 0xedfb1 ∧ seen seed 18432 0xedf3f ∧
    seen seed 6930 0xc399 ∧ seen seed 7362 0x9991 ∧
    seen seed 26935 0x4817b ∧ seen seed 26946 0x9a23 ∧ seen seed span seed := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
