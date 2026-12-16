import Rule30.QueueDialCommonEpoch

/-!
A right-moving column certificate with a separate period at each
depth. Compute candidate bits by prefix XOR. Accept them only after
checking the entire cyclic Rule 30 equations and the initial value.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Roll
open Ruler (frame)
open Plan.Packed (ones)
open Transit.Film (roll roll_bit)

structure Pair where
  n : Nat
  x : Nat
  y : Nat

def Pair.P (s : Pair) := 2^s.n

def copy (p w : Nat) (b : Bool) :=
  let r := w &&& ones p
  if b then r ||| (r <<< p) else r

def step (s : Pair) (b : Bool) : Pair :=
  let p := s.P
  let u := s.x ||| s.y
  let z := Alarm.integrate (ones p) ((u <<< 1) ||| b.toNat) s.n
  let flip := ((z ^^^ u).testBit (p-1) ^^ b)
  ⟨s.n+flip.toNat,
    if flip then z ||| ((z ^^^ ones p) <<< p) else z,
    copy p s.x flip⟩

def verified (s f : Pair) (b : Bool) :=
  let e := !(f.n==s.n)
  f.n==s.n+e.toNat && f.y==copy s.P s.x e && f.x.testBit 0==b &&
    roll f.P 1 f.x==(f.x ^^^ (f.y ||| copy s.P s.y e))

def build (z w : Nat) : Nat → Pair
  | 0 => ⟨0,0,0⟩
  | i+1 => step (build z w i) (z.testBit (w-1-i))

def check (z w : Nat) : Nat → Bool
  | 0 => true
  | i+1 => verified (build z w i) (build z w (i+1)) (z.testBit (w-1-i)) &&
      check z w i

def atTime (z w t i : Nat) :=
  let s := build z w (w-i)
  s.x.testBit (t%s.P)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Roll
