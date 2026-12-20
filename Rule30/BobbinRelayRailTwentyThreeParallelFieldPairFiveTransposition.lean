import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveProgram

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Conjugates and products of the two permutation records give every transposition. Adding the rank-four record gives an elementary overwrite in any direction.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

def exchange (a b : Digit) : Map := fun i => if i=a then b else if i=b then a else i

def word (a b : Digit) : List Op := match a,b with
  | 0,1 | 1,0 => [.c,.c,.c]
  | 0,2 | 2,0 => [.s,.c,.c,.c,.s]
  | 0,3 | 3,0 => [.c,.s,.c,.c,.c,.c,.c]
  | 0,4 | 4,0 => [.c,.c,.c,.c,.c,.s,.c]
  | 1,2 | 2,1 => [.s]
  | 1,3 | 3,1 => [.c,.c,.c,.c,.s,.c,.c]
  | 1,4 | 4,1 => [.c,.c,.s,.c,.c,.c,.c]
  | 2,3 | 3,2 => [.s,.c,.c,.c,.c,.s,.c,.c,.s]
  | 2,4 | 4,2 => [.s,.c,.s,.c,.c,.s,.c,.s,.c]
  | 3,4 | 4,3 => [.s,.c,.s,.c,.c,.s,.c,.s,.c,.c,.c]
  | _,_ => []

theorem transposition : ∀a b : Digit,Op.m ∉ word a b ∧
    ∀j : Digit,apply (word a b) j=exchange a b j := by decide +kernel

theorem involution : ∀a b j : Digit,exchange a b (exchange a b j)=j := by decide +kernel

def erase43 := [Op.m] ++ word 0 1 ++ word 2 3
def redirect (a b : Digit) :=
  let c := exchange a 4 b
  if a=b then [] else word a 4 ++ word c 3 ++ erase43 ++ word c 3 ++ word a 4

theorem erase43_ok (j : Digit) : apply erase43 j=if j=4 then 3 else j := by
  decide +revert +kernel

theorem overwrite (a b j : Digit) : apply (redirect a b) j=if j=a then b else j := by
  rw [redirect]
  split
  · subst b
    by_cases l : j=a
    · subst j
      rw [if_pos rfl]
      rfl
    rw [if_neg l]
    rfl
  · rename_i e
    simp only [append,erase43_ok,(transposition _ _).2]
    revert j e b a
    decide +kernel

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
