import Rule30.WatchHeadCanalUnisonAlias

import Rule30.WatchHeadCanalDyadContact

/-! A stationary detector for the first Bobbin pop.
The three payload choices distinguish terminator, X and Y.
Both switches off means no interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
open Compass.Pulse (Word)

def fuel : Option Bool → Nat
  | none => 0x161dc2988
  | some true => 0x161dc2989
  | some false => 0x161dc298d

structure Trial where
  key : Option Bool
  v : Bool
  w : Bool

namespace Trial
variable (c : Trial)

def A := (c.key==some false) ^^ c.v
def B := c.key.isSome ^^ c.w
def answer := !(c.A || c.B)

def seed := 0xf82aa71fca8c2 ||| (fuel c.key <<< 52)
def east := (if c.v then 2^822 else 0) ^^^ (if c.w then 2^820 else 0)
def line (t : Nat) := ((0x10d3c3af24b8e514b2db6d353ac568b59ad:Nat) >>> (t%137))%2

def next (t z : Nat) :=
  let y := ((z <<< 1) ||| line t) ^^^ (z ||| (z >>> 1))
  if t+1==768 then y ^^^ c.east else y

def good (t z : Nat) :=
  if t==3380 then (z>>>338)%8192==1370+4096*c.answer.toNat
  else (z>>>338)%4096!=1370

def scan : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,z => c.good t z && scan k (t+1) (c.next t z)

def Verified := c.scan 3850 0 c.seed=true

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
