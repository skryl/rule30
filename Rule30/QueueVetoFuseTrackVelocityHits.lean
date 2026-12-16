import Rule30.QueueVetoFuseTrackVelocityBand
import Rule30.CenterMasks

/-! A second certificate counts exact visits to a fixed ray. A
displacement is measured relative to the ray, signed in the direction
of drift in the current class. A bit records the number of visits and
the residual displacement. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity.Hits
open Center.Masks (repeatBlock repeat_bit)
set_option maxRecDepth 8192
set_option Elab.async false

structure Meter where
  post : Nat
  pre : Nat
  slow : Bool
  bits : Nat

def unpack (z : Nat) : Meter :=
  ⟨z%64,(z >>> 6)%64,z.testBit 12,z >>> 13⟩

def Meter.skip (x : Meter) := if x.slow then 12 else 0
def Meter.width (x : Meter) := if x.slow then 8 else 12

def Safe (x : Meter) :=
  x.post≤38 ∧ x.pre≤38 ∧ x.bits.testBit 64=true ∧ x.bits<2^(144*x.width)

def inc (x : Meter) (D : Nat) := if x.slow then 2 else D
def dec (x : Meter) (D : Nat) := if x.slow then D else 2

def zone (h : Nat) := repeatBlock 144 (2^(65+h)-1) 4
def center := repeatBlock 144 (2^64) 4

def moved (x : Meter) (D : Nat) := (x.bits <<< inc x D) >>> dec x D

def update (y x : Meter) (D : Nat) :=
  let v := moved x D
  (v &&& (zone y.post ^^^ center)) ||| ((v &&& center) <<< 144)

def Follows (y x : Meter) (D : Nat) :=
  if x.slow=y.slow then
    x.pre+dec x D≤y.pre+inc x D ∧ y.post+dec x D≤x.post+inc x D ∧
    update y x D &&& y.bits=update y x D
  else x.slow=false

def safeB (x : Meter) : Bool :=
  (x.post≤38) && (x.pre≤38) && x.bits.testBit 64 && (x.bits<2^(144*x.width))

def followsB (y x : Meter) (D : Nat) : Bool :=
  if x.slow=y.slow then
    let v := update y x D
    (x.pre+dec x D≤y.pre+inc x D) && (y.post+dec x D≤x.post+inc x D) &&
    (v &&& y.bits == v)
  else !x.slow

theorem safe {x : Meter} (h : safeB x=true) : Safe x := by
  simpa only [safeB,Safe,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem follows {y x : Meter} {D : Nat} (h : followsB y x D=true) : Follows y x D := by
  by_cases e : x.slow=y.slow <;>
    simpa only [followsB,Follows,e,if_true,if_false,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq,and_assoc,Bool.not_eq_true'] using h

end Rule30.QueueVeto.FuseTrack.Velocity.Hits
