import Rule30.PentaCordRoute

namespace Rule30.Penta.Cord
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove)
open Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}

def input (P A : Tape) : Word := Rail.commands P (A.map some)
def seed (P A : Tape) : Row := fun i =>
  if i<0 then Five.load (input P A) profile i else (packet 0).testBit i.toNat

theorem east (P A : Tape) (i : Int) (l : 7<i) : seed P A i=false := by
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show packet 0<2^8 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def size (P A : Tape) := 939+633*(Rail.width P*A.length)

theorem west (P A : Tape) (i : Int) (l : i< -↑(size P A)) :
    seed P A i=Recurrent.ground (i-92) := by
  have b := Five.Dwell.tail (input P A)
  have e : (input P A).length=Rail.width P*A.length := by
    rw [input,Rail.size,List.length_map]
  have z : i< -939-211*↑(3*(input P A).length : Nat) := by
    rw [e]
    unfold size at l
    omega
  rw [seed,if_pos (by omega),b i z,Five.Dwell.profile,if_pos (by omega)]

theorem mounted (P A : Tape) : Live (seed P A) (input P A) profile 0 := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro j _
  rw [seed,if_neg (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

end Rule30.Penta.Cord
