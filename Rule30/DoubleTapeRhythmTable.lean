import Rule30.DoubleTapeRhythmLanes

/-! The 32 rows are bitsets of possible next five-bit words. Each
edge changes at least one of the first four cells. On edges that
preserve the selector output, the three-bit rank decreases. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
open Rule30.Plan.Packed (ones)
open Lanes
set_option Elab.async false

def successors (u : Nat) :=
  let rows := 0x424404462a08280804000440828280020206000608080800090818412080a08004040404a080a00000000400440004000400040409081808000800082202200244440444a280a00004000400c48084000206000600080000010818082080a080020600060808080804000400444544040400044009091849aa88280809081848
  (rows >>> (32*u)) &&& 4294967295

def rank (u : Nat) := (0x30a25924928d30a2512493a2 >>> (3*u)) &&& 7

def selected (u : Nat) := select (u.testBit 0) (u.testBit 1) (u.testBit 2)

set_option maxHeartbeats 4000000 in
theorem edge (u v : Fin 32) :
    (successors u.val).testBit v.val=true →
    u.val%16≠v.val%16 ∧
    (selected u.val=selected v.val → rank v.val<rank u.val) := by
  decide +revert +kernel

theorem bounded (u : Fin 32) :
    0<rank u.val ∧ rank u.val≤(if selected u.val then 2 else 6) := by
  decide +revert +kernel

def result (u : Nat) := advance (seed u) 11

set_option maxHeartbeats 4000000 in
theorem parallel (u : Fin 32) :
    block (result u.val) 0 9=solid 302 9 ∧
    accepts (block (result u.val) 9 5) (successors u.val) 5=ones 2048 := by
  decide +revert +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
