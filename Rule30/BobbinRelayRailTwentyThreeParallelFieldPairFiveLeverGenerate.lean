import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The two literal-bit actions generate the full symmetric group on five states. A fourteen-switch replacement for each of the two original generators suffices.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

theorem join (u v : List Bool) (j : Digit) : result (u++v) j=result v (result u j) := by
  induction u generalizing j with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,result,result,ih]

def translate : Op → List Bool
  | .s => parse "11101001010010"
  | .c => parse "10010101001000"
  | .m => []

theorem instruction (a : Op) (h : a≠.m) (j : Digit) :
    result (translate a) j=a.update j := by
  cases a
  · decide +revert +kernel
  · decide +revert +kernel
  · contradiction

theorem translated (w : List Op) (h : Op.m ∉ w) (j : Digit) :
    result (w.flatMap translate) j=Five.apply w j := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at h
    rw [List.flatMap_cons,join,instruction a (Ne.symm h.1),ih h.2,Five.apply]

theorem symmetric (f : Map) (h : OneToOne f) :
    result ((Five.complete f).flatMap translate)=f := by
  funext j
  rw [translated _ (permutation h),Five.correct]

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
