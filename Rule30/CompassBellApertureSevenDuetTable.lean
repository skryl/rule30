import Rule30.CompassBellApertureSevenPairCircuit

/-!
All four generated pairs occur in ordinary runs. Each of the sixteen
49-tick programs is also certified for independent changes to the
two computed cells in each of the four contexts.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet
open PairGate (Gate eval)

def program (g : Gate) : Nat :=
  [0x1ff2ff4891205, 0x1efed7fafeee5, 0x15ebff76f0505, 0x1f6d2fd5c5f05,
   0x12c7dd36d7f05, 0x0f5be35ffef85, 0x0917ff3bd0be5, 0x0cbf957e57205,
   0x1cbf957e57205, 0x1917ff3bd0be5, 0x1f5be35ffef85, 0x1ec7dd36d7f05,
   0x0f6d2fd5c5f05, 0x05fdf7cfbc505, 0x0efed7fafeee5, 0x1bfaff4891205][g.val]!

def span (a b : Bool) : Nat :=
  if a then if b then 49 else 34 else if b then 30 else 42

def word (a b : Bool) : Nat :=
  if a then if b then 0xebd660b0c161 else 0x656c8161
  else if b then 0x44f0961 else 0x172f6b04161

def first (a b : Bool) := decide (a=b)
def second (a _ : Bool) := a

def value (g : Gate) (a b f e : Bool) := eval g (first a b ^^ f) (second a b ^^ e)

def sample (a b f e : Bool) :=
  let y := if f then word a b ^^^ 2^14 else word a b
  let z := if e then y ^^^ 2^15 else y
  z%2^span a b

def check (g : Gate) := ∀ a b f e : Bool,
    Motion.check 1 1 (· == (value g a b f e).toNat) (Motion.pulses 49 (program g))
      ⟨span a b,[sample a b f e]⟩=true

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

end Rule30.Watched.Control.Seven.Edge.Duet
