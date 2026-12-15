import Rule30.ForwardLoomChorus

/-! Each phase admits a subset of the eight triples. A forward test
needs four previous samples, a backward test two future samples.
The intersection determines all three cells. Exterior bits are free. -/
namespace Rule30.ForwardLoom.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare

abbrev Triple := Fin 8

def output (a : Triple) := a.val.testBit 0 && a.val.testBit 2
def edge (a b : Triple) : Bool :=
  b.val.testBit 1 == localRule (a.val.testBit 0) (a.val.testBit 1) (a.val.testBit 2) &&
  (!(a.val.testBit 2) || b.val.testBit 2 == !(a.val.testBit 1))

def inside (mask : Nat) (p : Phase) (a : Triple) :=
  mask.testBit (8*p.val+a.val)=true

def past : Nat → Nat
  | 0 => 0x5f5fa0a0a05fa05fa0a05f
  | 1 => 0x5f132020a013a01320a05f
  | 2 => 0x5f102020a013a01020a05f
  | 3 => 0x40102020a013801020a05f
  | _ => 0x40102020a003801020a00c

def future : Nat → Nat
  | 0 => past 0
  | 1 => 0x5f5fa020201fa01fa0201f
  | _ => 0x4f5fa0202009a01fa02009

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem seed : ∀ p : Phase, ∀ a : Triple,
    output a=pulse p → inside (past 0) p a := by
  unfold inside
  decide +kernel

theorem forward : ∀ j : Fin 4, ∀ p : Phase, ∀ a b : Triple,
    inside (past j.val) p a → edge a b=true → output b=pulse (advance p 1) →
    inside (past (j.val+1)) (advance p 1) b := by
  unfold inside
  decide +kernel

theorem reverse : ∀ j : Fin 2, ∀ p : Phase, ∀ a b : Triple,
    inside (future j.val) (advance p 1) b → edge a b=true → output a=pulse p →
    inside (future (j.val+1)) p a := by
  unfold inside
  decide +kernel

theorem fixed : ∀ p : Phase, ∀ a b : Triple,
    inside (past 4) p a → inside (future 2) p a →
    inside (past 4) p b → inside (future 2) p b → a=b := by
  unfold inside
  decide +kernel

end Rule30.ForwardLoom.Chorus
