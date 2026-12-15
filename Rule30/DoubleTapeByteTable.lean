import Rule30.DoubleTapeRipple

/-! Two more independent carry stages below the first six data rays. -/
set_option Elab.async false
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte

def bottom (p g h : Bool) :=
  (((if p then 428 else 1478)+g.toNat) <<< 22) |||
    ((if p then 881472 else 201898)+h.toNat)

def window (p a b c d e f g h hit : Bool) : Band :=
  ⟨110,bottom p g h ||| ((control p a b c d e f hit).word <<< 34)⟩

def active (p a b c d e f hit : Bool) :=
  enable p a b c hit && (d == p) && (e == p) && (f == p)

theorem opening (p g h : Bool) :
    let w := bottom p g h
    w<2^34 ∧ w.testBit 22=g ∧ w.testBit 0=h := by
  decide +revert +kernel

set_option maxRecDepth 6000
set_option maxHeartbeats 20000000

theorem table (p a b c d e f g h hit : Bool) :
    let w := window p a b c d e f g h hit
    let pulse := active p a b c d e f hit
    (w.after 49).Shows 22 (g ^^ pulse) ∧
    (w.after 62).Shows 0 (h ^^ (pulse && (g == p))) := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +revert +kernel

theorem seventh (p g h hit : Bool) :
    let w := window p p p p p p p g h hit
    (((w.after 42).flip 34).after 7).Shows 22 (g ^^ !hit) := by
  decide +revert +kernel

theorem eighth (p h hit : Bool) :
    let w := window p p p p p p p p h hit
    (((w.after 49).flip 22).after 13).Shows 0 (h ^^ !hit) := by
  decide +revert +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
