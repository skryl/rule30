import Rule30.CompassBellCrestTempoFieldDuoState

/-! A uniform pair of operands. One isolated control edit changes
which later result can change the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Rule30.HiddenTile

def stripe : Nat := 0x1555555555555555555555555555555
def bits (a b : Bool) := 2466+2^12*(10+32*a.toNat+b.toNat+2^9*stripe)
def delay (a : Bool) := if a then 2 else 6
def later (v t : Nat) := Pace.roll (Pace.roll (body v) t ^^^ 2^21) (8-t)
def signal (s : Nat) := s.testBit 1
def put (s : Nat) (e : Bool) := if e then s ^^^ 2 else s
def prior (s : Nat) := series 12 s
def one (s : Nat) := advance (prior s)
def again (s : Nat) (e : Bool) := series 4 (put (one s) e)
def two (s : Nat) (e : Bool) := advance (again s e)
def finish (s : Nat) (e f : Bool) := advance (put (two s e) f)

def nextBit (a b e : Bool) := if e then a || b else b
def answer (a b e f : Bool) :=
  if e then (if f then !b else !a || b)
  else (if f then a || !b else a || b)

def Checks (s : Nat) (a b e f : Bool) :=
  (prior s)%128%16≠8 ∧ signal (one s)=a ∧
    (again s e)%128%16≠8 ∧ signal (two s e)=nextBit a b e ∧
    (finish s e f).testBit 0=false ∧ signal (finish s e f)=answer a b e f

set_option maxRecDepth 3000 in
set_option maxHeartbeats 10000000 in
theorem verified (a b e f : Bool) : Checks (advance (bits a b)) a b e f := by
  unfold Checks
  cases a <;> cases b <;> cases e <;> cases f <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 10000000 in
theorem secondTap (a b : Bool) :
    let s := later (bits a b) (delay a)
    signal (one s)=a ∧ signal (two s false)=(!b) ∧
      (finish s false false).testBit 0=false ∧
      signal (finish s false false)=(a || !b) := by
  cases a <;> cases b <;> decide +kernel

theorem cells (a b : Bool) :
    (bits a b).testBit 12=b ∧ (bits a b).testBit 17=a ∧
      bits (!a) b=(bits a b ^^^ 2^17) ∧ bits a (!b)=(bits a b ^^^ 2^12) := by
  cases a <;> cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
