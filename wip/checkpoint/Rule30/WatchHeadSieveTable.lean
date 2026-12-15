import Rule30.WatchHeadSentryReturn

/-! A lower cut two sites behind the recurring flag. Each phase fixes sites 1 to 26 and allows a set of five-bit values to their right. The check covers both inputs at site 32 on every individual tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def profile : Nat → Nat × Nat
  | 0 => (0x2bf1de4, 0xe6d7e457)
  | 1 => (0x281a43e, 0xc6d7c457)
  | 2 => (0x2c2be42, 0xc6c7c447)
  | 3 => (0x26683e6, 0x46474447)
  | 4 => (0x3bac43a, 0x46464446)
  | 5 => (0x8a6e4a, 0x44444444)
  | 6 => (0x1dba3fa, 0x88880888)
  | 7 => (0x48b40b, 0x22220222)
  | 8 => (0x2fd9618, 0xa828a028)
  | 9 => (0x204f32d, 0x10111111)
  | 10 => (0x30f1de4, 0xa282a082)
  | 11 => (0x191a43e, 0x5154115)
  | 12 => (0x2fabe42, 0xd1c95889)
  | 13 => (0x20a83e6, 0x13972197)
  | 14 => (0x31ac43a, 0xe7d7e1d6)
  | 15 => (0x1aa6e4a, 0xe7d5e555)
  | 16 => (0x2aba3fa, 0xd9c95889)
  | 17 => (0x2a8b40b, 0x13972197)
  | 18 => (0x2ad9618, 0xe7d7e1d6)
  | 19 => (0x2a4f32d, 0xe7d5e555)
  | _ => (0x2bf1de4, 0xe6d7e457)

def pulse (t : Nat) := (0xf771f:Nat).testBit (t%20)
def allowed (z : Nat) := (profile 0).2.testBit (z%32)=true
def seed (z : Nat) := (profile 0).1+2^26*z
def station (z : Nat) := waiting (seed z)
def field (t x : Nat) := x%2^26=(profile t).1 ∧ (profile t).2.testBit (x/2^26%32)=true
def detected (x : Nat) :=
  x.testBit 21 && !x.testBit 22 && x.testBit 23 && !x.testBit 24 && !x.testBit 25
def trip (t x : Nat) := t=15 ∧ x.testBit 26=true

instance (t x : Nat) : Decidable (field t x) := by unfold field;infer_instance
instance (t x : Nat) : Decidable (trip t x) := by unfold trip;infer_instance

def transition (t x : Nat) :=
    (clock t=false → x.testBit 0=false) ∧
    x.testBit 25=pulse t ∧ detected x=false ∧
    ∀ b : Fin 2, let y := Watched.tick (clock t) (x+2^31*b.val)
                 if trip t x then detected y=true else field (t+1) y
instance (t x : Nat) : Decidable (transition t x) := by unfold transition;infer_instance

set_option maxHeartbeats 2000000 in
theorem check : ∀ t : Fin 20, ∀ k : Fin 32,
    (profile t.val).2.testBit k.val=true →
    transition t.val ((profile t.val).1+2^26*k.val) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
