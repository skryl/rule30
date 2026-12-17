import Rule30.TrackKilnSix

/-!
Three further single-site writes test the value as it travels toward
the other record. These tests compose. The first generated bit remains
visible on the same right-moving ray at all three contacts.
-/
namespace Rule30.TrackKiln.Unit.Pair
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes Packet
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000

def wave1 (z : Nat) := evolve z 21
def wave2 (z : Nat) (r : Bool) := evolve (toggle (wave1 z) 660 1 r) 208
def wave3 (z : Nat) (r s : Bool) := evolve (toggle (wave2 z r) 369 1 s) 195
def wave4 (z : Nat) (r s t : Bool) := evolve (toggle (wave3 z r s) 125 1 t) 91

theorem chain (a b c d f g r s t : Bool) :
    let u := a ^^ f
    let v := b ^^ g
    let z := test (evolve (strip a b c d) 77) f g
    (wave1 z).testBit 9=u ∧ (wave1 z).testBit 660=v ∧
    (wave2 z r).testBit 9=u ∧ (wave2 z r).testBit 369=(v ^^ r) ∧
    (wave3 z r s).testBit 9=u ∧ (wave3 z r s).testBit 125=(v ^^ r ^^ s) ∧
    slab (wave4 z r s t) 0 2=answer u (v ^^ r ^^ s ^^ t) := by
  decide +revert +kernel

end Rule30.TrackKiln.Unit.Pair
