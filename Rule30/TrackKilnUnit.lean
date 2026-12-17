import Rule30.TrackKilnSource
import Rule30.Packet

/-!
A longer cone joins the source's first halving to its first
data-dependent substitution. Every entry of both variable-length
tapes has a physical cell, with zeros in unused slots. Only one X
letter selects the data. Marking the generated records is optional
and is used solely for independent intervention tests.
-/
namespace Rule30.TrackKiln.Unit
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes Packet
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def program : Word := [false,true]
def expansion (a : Bool) := Track.emit program a

/-- A 20-cell slot, either Y(0) followed by a spacer and eight zero
padding cells, or Y(0) Y(1) and a spacer. -/
def expanded (a : Bool) : Word :=
  Track.Shape.bit false ++ (if a then Track.Shape.bit true else blank) ++
    [false,false,false,false]

/-- A 16-cell slot, holding zero, one or two raw X letters. -/
def result (keep a : Bool) :=
  if keep then X false ++ output a true else blank ++ blank

/-- The constant part of the 170-cell cone. The two phase masks do
not depend on the source data. Bits 123 through 130 are initially low. -/
def mask (live keep : Bool) : Nat :=
  if live then
    if keep then 0x10003007edd34a98184f85c5dcc21dcf5d6 else 0x10003007edd34a98184f85c5dcc21459d32
  else
    if keep then 0x10003007edc030a0184d85c5dcc21459d32 else 0x10003007edc030a0184f85c5d0000000000

def seed (live keep a : Bool) := mask live keep ||| ((if a then 2 else 1) <<< 123)
def toggle (x start width : Nat) (on : Bool) :=
  x ^^^ (if on then Packed.ones width <<< start else 0)

def slab (x offset len : Nat) : Word :=
  (List.range len).map fun i => x.testBit (offset+i)

theorem slabRead {x : Row} {j : Int} {n z : Nat} (h : Has x j n z)
    (off len : Nat) (bound : off+len≤n) : slice x (j+off) len=slab z off len := by
  apply List.ext_getElem
  · simp [slab]
  intro k l _
  have r : k<len := by simpa using l
  simp only [get_slice,slab,List.getElem_map,List.getElem_range]
  rw [h _ (by omega)]
  congr 1;omega

def turn1 (l q a u : Bool) := toggle (evolve (seed l q a) 17) 99 2 u
def turn2 (l q a u v : Bool) := toggle (evolve (turn1 l q a u) 13) 79 2 (l && v)
def turn3 (q a u v r : Bool) := toggle (evolve (turn2 true q a u v) 29) 35 1 r
def turn4 (q a u v r : Bool) := evolve (turn3 q a u v r) 18

theorem before (l q a : Bool) :
    slab (mask l q) 123 8=blank ∧ slab (seed l q a) 123 8=X a := by
  decide +revert +kernel

theorem opening (l q a u v : Bool) :
    slab (turn1 l q a u) 97 12=Y (a ^^ u) ∧
    slab (turn2 l q a u v) 79 8=output l (a ^^ u ^^ v) := by
  decide +revert +kernel

def control (q : Bool) := if q then bits "000000100100011110010111"
  else bits "100100101011000000000010"

/-- Entire valid cone, including all controls and padding, is restored
even if the earlier records were changed independently. -/
theorem restored (q a u v r : Bool) :
    slab (turn3 q a u v r) 0 52=control q ++ expanded (a ^^ u ^^ v ^^ r) ++ blank := by
  decide +revert +kernel

theorem closing (q a u v r : Bool) :
    slab (turn3 q a u v r) 24 20=expanded (a ^^ u ^^ v ^^ r) ∧
    slab (turn4 q a u v r) 0 16=result q (a ^^ u ^^ v ^^ r) := by
  decide +revert +kernel

end Rule30.TrackKiln.Unit
