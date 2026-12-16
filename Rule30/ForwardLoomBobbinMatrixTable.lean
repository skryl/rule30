import Rule30.ForwardLoomBobbinStripeTriple

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! Five literal cells in a repeating 533-cell field. Bit zero of
an address block is its westernmost site. No local Boolean formula
enters the initial row. -/

abbrev Mask := Fin 32
def mark (m : Mask) (j : Nat) := m.val.testBit j
def cell (j : Nat) := [539,553,573,528,541][j]!
def gate (m : Mask) := (m==0) ||
  (mark m 3 && if mark m 4 then !mark m 0 else mark m 0 || !(mark m 1 || mark m 2))

def stock : Nat :=
  0x2d0e8dd86cf2c96a26538f3f95bdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c79fcadef734703d2108eb4c22f9ce94bb3b07397bc4e4c4e784379fb79c67287048735cf64c7e4ea389fb41f95a6f04b107a5d0c7cdc45e2c
def single (b : Bool) (j : Nat) := if b then 2^j else 0
def scatter (m : Mask) :=
  single (mark m 0) 539 ^^^ single (mark m 1) 553 ^^^ single (mark m 2) 573 ^^^
  single (mark m 3) 528 ^^^ single (mark m 4) 541
def block (m : Mask) := stock ^^^ scatter m

def time (m : Mask) := [
    0,2,249,2,223,2,171,2,375,310,300,310,429,310,326,310,
    274,15,209,15,352,15,209,15,181,209,181,170,181,209,181,170][m.val]!
def hops (m : Mask) := [
    0,13,13,13,13,13,13,13,11,11,12,11,11,11,12,11,
    12,13,12,13,12,13,12,13,12,12,12,12,12,12,12,12][m.val]!
def phase (m : Mask) := (24-hops m)%13
def packet (m : Mask) := block m >>> (41*hops m+1)

theorem geometry : ∀m : Mask, hops m≤13 ∧ time m≤429 ∧
    (mark m 3=true → 41*hops m<528) ∧
    (gate m=true → m≠0 → time m+129*hops m=if m=8 then 1794 else 1729) := by
  decide +kernel

theorem contacts : ∀r : Fin 5, 528≤cell r.val ∧ cell r.val≤573 ∧
    cell r.val≠533 ∧ stock.testBit (cell r.val)=false ∧
    ∀m : Mask,(scatter m).testBit (cell r.val)=mark m r.val := by decide +kernel

set_option maxRecDepth 12000
set_option maxHeartbeats 80000000

theorem reference : ∀i : Fin 1066,stock.testBit i.val=ground 11 (1066-i.val) := by
  decide +kernel

theorem response : ∀m : Mask,m≠0 →
    inspect (if gate m then sends else sleeps) (time m) (phase m) (packet m)=true := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Matrix
