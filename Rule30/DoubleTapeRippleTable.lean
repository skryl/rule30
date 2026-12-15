import Rule30.DoubleTapeBand

/-! Six data bits. The three low bits close together, then each
successive higher bit uses an earlier physical output. -/
set_option Elab.async false
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple
open Ruler

def extra (p d e f : Bool) :=
  ((1894+16*p.toNat+d.toNat) <<< 40) |||
  (((if p then 238720 else 339970)+e.toNat) <<< 20) |||
  ((if p then 289806 else 3028)+f.toNat)

def control (p a b c d e f hit : Bool) : Band :=
  ⟨76,extra p d e f ||| (field p a b c hit <<< 52)⟩

def enable (p a b c hit : Bool) :=
  hit && (a == p) && (b == p) && (c == p)

theorem opening (p d e f : Bool) :
    let w := extra p d e f
    w < 2^52 ∧ w.testBit 40=d ∧ w.testBit 20=e ∧ w.testBit 0=f := by
  decide +revert +kernel

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem table (p a b c d e f hit : Bool) :
    let w := control p a b c d e f hit
    let pulse := enable p a b c hit
    (w.after 19).Shows 40 (d ^^ pulse) ∧
    (w.after 30).Shows 20 (e ^^ (pulse && (d == p))) ∧
    (w.after 42).Shows 0 (f ^^ (pulse && (d == p) && (e == p))) := by
  cases p <;> cases a <;> cases b <;> cases c <;> decide +revert +kernel

theorem fourth (p d e f hit : Bool) :
    let w := control p p p p d e f hit
    (w.after 11).Shows 52 (p ^^ hit) ∧
    (((w.after 11).flip 52).after 8).Shows 40 (d ^^ !hit) := by
  decide +revert +kernel

theorem fifth (p e f hit : Bool) :
    let w := control p p p p p e f hit
    (((w.after 19).flip 40).after 11).Shows 20 (e ^^ !hit) := by
  decide +revert +kernel

theorem sixth (p f hit : Bool) :
    let w := control p p p p p p f hit
    (((w.after 30).flip 20).after 12).Shows 0 (f ^^ !hit) := by
  decide +revert +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple
