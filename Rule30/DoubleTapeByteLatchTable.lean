import Rule30.DoubleTapeBytePair

/-! The physical command bit can be varied independently of the
control program and all cells above its first neighbor. -/
set_option Elab.async false
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte

def start (p a b c d e f g h : Bool) :=
  bottom p g h ||| ((extra p d e f ||| ((code p a b c ||| (1 <<< 20)) <<< 52)) <<< 34)

def waiting (p a b c d e f g h : Bool) := E (start p a b c d e f g h) &&& mask 106

def launch (p a b c d e f g h r : Bool) : Band :=
  ⟨108,waiting p a b c d e f g h ||| ((r.toNat+2) <<< 106)⟩

def lead (p a : Bool) := waiting p a false false false false false false false >>> 92

def cap (p a r : Bool) := lead p a ||| ((r.toNat+2) <<< 14)

theorem justHigh (p a b c d e f g h : Bool) :
    waiting p a b c d e f g h >>> 92=lead p a := by
  decide +revert +kernel

theorem capBound (p a r : Bool) : lead p a<2^14 ∧ cap p a r<2^16 := by
  decide +revert +kernel

theorem firstBit (p a r : Bool) (v : Fin 32) :
    ((Band.mk 21 (cap p a r ||| (v.val <<< 16))).after 10).Shows 0 (a ^^ r) := by
  decide +revert +kernel

def High (w : Band) (z : Nat) :=
  (w.after 10).Shows 89 (z.testBit 1) ∧
  (w.after 10).Shows 86 (z.testBit 2) ∧
  (w.after 18).Shows 74 (z.testBit 3) ∧
  (w.after 29).Shows 54 (z.testBit 4) ∧
  (w.after 41).Shows 34 (z.testBit 5) ∧
  (w.after 48).Shows 22 (z.testBit 6) ∧
  (w.after 61).Shows 0 (z.testBit 7)

set_option maxRecDepth 7000
set_option maxHeartbeats 18000000

theorem flagTable (p a b c d e f g h r : Bool) :
    High (launch p a b c d e f g h r) ((number a b c d e f g h+addend p r)%256) := by
  unfold High
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    decide +revert +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
