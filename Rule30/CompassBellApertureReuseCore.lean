import Rule30.CompassBellApertureReuseLane

/-!
Three independent literal inputs in an 11-bit payload.
The first gate computes x XOR y. The original x also reappears
at a site which was constant one tick earlier and supplies the
second comparison with z. Either gate result can be changed
alone before the final NOR.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse

open Watched.Control.Twelve

def payload (x y z : Bool) :=
  0x53d ||| (x.toNat <<< 7) ||| (y.toNat <<< 1) ||| (z.toNat <<< 9)

def send (x y z : Bool) := block (payload x y z)
def mark (x y z : Bool) := (!(x ^^ y) && (x ^^ z))
def gateA (x y a : Bool) := (x ^^ y) ^^ a
def gateB (x z b : Bool) := (!(x ^^ z)) ^^ b
def joined (x y z a b : Bool) := !(gateA x y a || gateB x z b)

/-- The optional archive change is a separate single-site trial. -/
def result (x y z a b g : Bool) :=
  if g then (!(x ^^ y) && ((!x) || z)) else joined x y z a b

def three (x y z a g : Bool) :=
  let w := go 1 (send x y z)
  if g then w ^^^ 2^18 else if a then w ^^^ 2^16 else w

def six (x y z a b g : Bool) :=
  let w := go 1 (three x y z a g)
  if g then w else if b then w ^^^ 2^21 else w

def two (x : Nat) := Watched.tick true (Watched.tick false x)

theorem local_input : ∀ x y z : Bool,
    let w := send x y z
    let t := go 1 w
    w.testBit 13=y ∧ w.testBit 19=x ∧ w.testBit 21=z ∧
    (two w).testBit 18=true ∧ safe 1 w=true ∧
    t.testBit 16=(x ^^ y) ∧ t.testBit 18=x := by decide +kernel

theorem local_second : ∀ x y z a g : Bool,
    let t := three x y z a g
    safe 1 t=true ∧
    t.testBit 16=gateA x y (a && !g) ∧ t.testBit 18=(x ^^ g) ∧
    (go 1 t).testBit 21=(!(t.testBit 18 ^^ z)) := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem local_join : ∀ x y z a b : Bool,
    let w := six x y z a b false
    let u := two w
    w.testBit 21=gateB x z b ∧ u.testBit 17=true ∧
    u.testBit 18=gateA x y a ∧ u.testBit 19=gateB x z b ∧
    (go 1 w).testBit 18=joined x y z a b := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem local_result : ∀ x y z a b g : Bool,
    let w := six x y z a b g
    let v := go 8 w
    safe 8 w=true ∧ v.testBit 0=true ∧
    Tag (move v) (!(result x y z a b g)) := by unfold Tag;decide +kernel

theorem standard (x y z : Bool) : result x y z false false false=mark x y z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem criterion (x y z : Bool) : mark x y z=true ↔ x=y ∧ y≠z := by
  cases x <;> cases y <;> cases z <;> decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse
