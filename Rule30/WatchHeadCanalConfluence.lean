import Rule30.WatchHeadCanalDyadContact

/-! A configurable test fixture. All three switches off means no
interventions. The first switch flips rail 5 after the first
regeneration. Both last switches address the second regeneration.
Packed checker for one fixed 30-cell prefix and its adjoining bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
open Dyad (fuel bornA bornB slotA slotB)

structure Trial where
  a : Bool
  b : Bool
  u : Bool
  v : Bool
  w : Bool

namespace Trial
variable (c : Trial)

def e := bornA c.a
def f := bornB c.a c.b
def first := c.e+42+slotA c.a c.b
def left := c.f+42+slotB c.a c.b
def right := c.f+42+slotA c.a c.b

def A := (!c.a ^^ c.u) ^^ c.v
def B := (!c.b && !(c.a && c.u)) ^^ c.w
def answer := !(c.A || c.B)

def seed := 0x266aa71fca8c2 ||| (Dyad.fuel c.a c.b <<< 52)
def east := (if c.v then 2^(c.right+10) else 0) ^^^ (if c.w then 2^(c.left+10) else 0)
def west := if c.u then 2^(c.first+10) else 0

def line (t : Nat) := ((0x10d3c3af24b8e514b2db6d353ac568b59ad:Nat) >>> (t%137))%2

def next (t z : Nat) :=
  let y := ((z <<< 1) ||| line t) ^^^ (z ||| (z >>> 1))
  if t+1==c.e then y ^^^ c.west
  else if t+1==c.f then y ^^^ c.east else y

def good (t z : Nat) :=
  if t==12279 then (z>>>1129)%2147483648==359222509+1073741824*c.answer.toNat
  else (z>>>1129)%1073741824!=359222509

def scan : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,z => c.good t z && scan k (t+1) (c.next t z)

def Verified := c.scan 12749 0 c.seed=true

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Confluence
