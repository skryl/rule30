import Rule30.ForwardLoomBraidBell110LinkIntact

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Packet (evolve)
abbrev Pin := Fin 4

def site (i : Pin) : Nat := [2914,2907,2906,2903][i.val]!
def flip (i : Pin) : Row := fun j => before j ^^ decide (j=↑(site i))

def test (v : Nat) := mux (v.testBit 2) (v.testBit 3) (v.testBit 4)
def baseWord := evolve (launch (bits true)) 1873
def patchWord (i : Pin) := baseWord ^^^ (1<<<(7171+site i))
def firstWord (i : Pin) := evolve (patchWord i) 7177
def predicted (i : Pin) := upper (reset (firstWord i))

set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000

theorem check0 : test (firstWord 0)=false ∧ test (predicted 0)=false := by decide +kernel
theorem check1 : test (firstWord 1)=false ∧ test (predicted 1)=false := by decide +kernel
theorem check2 : test (firstWord 2)=false ∧ test (predicted 2)=false := by decide +kernel
theorem check3 : test (firstWord 3)=false ∧ test (predicted 3)=false := by decide +kernel

theorem verified (i : Pin) : test (firstWord i)=false ∧ test (predicted i)=false := by
  rcases (by decide : ∀i : Pin,i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  exact check3

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
