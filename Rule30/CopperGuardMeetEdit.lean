import Rule30.CopperGuardMeetContact

/-!
At the common generated command flip only the physical input to the
station. On one copy this vetoes the report through the unmodified
empty date. On the other it creates a first report 72 ticks later.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open Pad (detector)

def altered (b : Bool) (t : Nat) :=
  if t<444 then run (start b) t else run (edit b) (t-444)
def touched (b : Bool) := Ray.walk (prior b) 444 ^^^ 2^191

private theorem tweak {x : Row} {w : Nat} {b : Bool}
    (a : Top x (-↑(160:Nat)) w) (c : x 31=b) :
    Top (Queue.Tower.trial x 31 (!b)) (-↑(160:Nat)) (w ^^^ 2^191) := by
  intro i
  rw [Queue.Tower.trial,Nat.testBit_xor,Nat.testBit_two_pow,←a]
  by_cases g : i=191
  · rw [g,show -(↑(160:Nat):Int)+↑(191:Nat)=31 by decide,if_pos rfl,c]
    cases b <;> decide
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem changed (b : Bool) : Top (edit b) (-↑(160:Nat)) (touched b) :=
  tweak (shift (n:=604) (seed b) 444 (by decide)) (polarity b)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checks : safe 161 160 (touched false)=true ∧ safe 72 160 (touched true)=true ∧
    mark (Ray.walk (touched true) 72) 88=true := by decide +kernel

theorem veto (t : Nat) (l : t≤604) : ¬detector.fires (altered false t) := by
  rw [altered]
  split
  · exact firstReport.2 t (by omega)
  exact exclude (changed false) (by decide : 161≤160+1) checks.1 _ (by omega)

theorem ignite :
    detector.fires (altered true 516) ∧ ∀ t<516, ¬detector.fires (altered true t) := by
  constructor
  · rw [altered,if_neg (by decide)]
    exact (detectorAt (shift (changed true) 72 (by decide))).mpr checks.2.2
  intro t l
  rw [altered]
  split
  · exact never t
  exact exclude (changed true) (by decide : 72≤160+1) checks.2.1 _ (by omega)

end Rule30.Copper.GuardMeet
