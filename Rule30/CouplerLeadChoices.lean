import Rule30.CouplerLeadEdit

/-! Count diagnostic choices with the uniform two-visit guarantee. -/
namespace Rule30.Coupler.Wicket.Lead
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 4096

variable {x : Row} {a i : Int} {k t : Nat}

theorem single : ∀j : Fin 11,admissible (2^j.val)=true ↔
    j.val=2 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=9 := by decide +kernel

def wires (w : Nat) := (w &&& 1) <<< 2 ||| (w &&& 62) <<< 4
def independent (w : Nat) := (List.range 64).all fun z =>
  z==0 || (z &&& w) != z || admissible (wires z)
def size (w : Nat) := (List.range 6).countP w.testBit

set_option maxHeartbeats 6000000 in
theorem largest : ∀w : Fin 64,independent w.val=true → size w.val≤3 := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem triples : (List.range 64).countP (fun w => independent w && size w == 3)=10 :=
  by decide +kernel

set_option maxHeartbeats 6000000 in
theorem count : (List.range 2048).countP admissible=157 := by decide +kernel

end Rule30.Coupler.Wicket.Lead
