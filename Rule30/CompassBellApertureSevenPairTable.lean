import Rule30.CompassBellApertureSevenMounted

/-!
A common 55-tick read for all sixteen binary maps of the generated
cells at 2 and 17. The proof checks the entire truth table even
when both cells are independently changed after generation.
-/
namespace Rule30.Watched.Control.Seven.Edge.PairGate

abbrev Gate := Fin 16

def program (g : Gate) : Nat :=
  [0x7cbf97fa97fbbf, 0x7f5d2ffeefbfbf, 0x4bfd7fecbffbbf, 0x7effaef97ddfff,
   0x6f5bbfe5ffbfbf, 0x6eeeffae97fbbf, 0x57fb5eeffdebff, 0x1277ffeaeffbbf,
   0x5277ffeaeffbbf, 0x17fb5eeffdebff, 0x65ff77fa97fbbf, 0x6fbbe5feefbfbf,
   0x57a4effd5febff, 0x7bfd7fecbffbbf, 0x245e5ffeefbfbf, 0x7bff97fa97fbbf][g.val]!

def eval (g : Gate) (u v : Bool) := g.val.testBit (u.toNat+2*v.toNat)
def first (a b : Bool) := !a || b
def second (a b : Bool) := decide (a=b)
def value (g : Gate) (a b f e : Bool) := eval g (first a b ^^ f) (second a b ^^ e)
def tweak (f : Bool) (x : Nat) := if f then x ^^^ 2^1 else x
def sample (a b f e : Bool) := tweak f (toggled e (wordAt a b))%2^widthAt a b

def check (g : Gate) := ∀ a b f e : Bool,
    Motion.check 1 1 (· == (value g a b f e).toNat) (Motion.pulses 55 (program g))
      ⟨widthAt a b,[sample a b f e]⟩=true

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

private theorem gate0 : check 0 := by unfold check;decide +kernel
private theorem gate1 : check 1 := by unfold check;decide +kernel
private theorem gate2 : check 2 := by unfold check;decide +kernel
private theorem gate3 : check 3 := by unfold check;decide +kernel
private theorem gate4 : check 4 := by unfold check;decide +kernel
private theorem gate5 : check 5 := by unfold check;decide +kernel
private theorem gate6 : check 6 := by unfold check;decide +kernel
private theorem gate7 : check 7 := by unfold check;decide +kernel
private theorem gate8 : check 8 := by unfold check;decide +kernel
private theorem gate9 : check 9 := by unfold check;decide +kernel
private theorem gate10 : check 10 := by unfold check;decide +kernel
private theorem gate11 : check 11 := by unfold check;decide +kernel
private theorem gate12 : check 12 := by unfold check;decide +kernel
private theorem gate13 : check 13 := by unfold check;decide +kernel
private theorem gate14 : check 14 := by unfold check;decide +kernel
private theorem gate15 : check 15 := by unfold check;decide +kernel

theorem verified (g : Gate) : check g := by
  have a : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 ∨ g=8 ∨ g=9 ∨ g=10 ∨ g=11 ∨ g=12 ∨ g=13 ∨ g=14 ∨ g=15 :=
    (show ∀ g : Gate,g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 ∨ g=8 ∨ g=9 ∨ g=10 ∨ g=11 ∨ g=12 ∨ g=13 ∨ g=14 ∨ g=15 by decide) g
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gate0
  · exact gate1
  · exact gate2
  · exact gate3
  · exact gate4
  · exact gate5
  · exact gate6
  · exact gate7
  · exact gate8
  · exact gate9
  · exact gate10
  · exact gate11
  · exact gate12
  · exact gate13
  · exact gate14
  · exact gate15

end Rule30.Watched.Control.Seven.Edge.PairGate
