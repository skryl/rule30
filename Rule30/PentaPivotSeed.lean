import Rule30.PentaPivotLibrary

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}
variable {u v : Word}

def infinite (u : Word) (s : Digit) : Row := fun i =>
  if i<0 then load u (fun _ => false) i else (packet s).testBit i.toNat

def seed (u : Word) (s : Digit) : Row := fun i =>
  if i< -73*↑u.length then false else infinite u s i

theorem finite (u : Word) (s : Digit) (i : Int)
    (l : i< -73*↑u.length ∨ 7<i) : seed u s i=false := by
  unfold seed
  split
  · rfl
  rw [infinite,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show packet s<2^8 by revert s;decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem setup (u : Word) (s : Digit) :
    Held (infinite u s) (load u (fun _ => false)) s := by
  constructor
  · intro i hi;rw [infinite,if_pos hi]
  intro i _
  rw [infinite,if_neg (by omega),Int.zero_add,show (↑i:Int).toNat=i by omega]

theorem same {n t : Nat} {i : Int} (l : n≤u.length)
    (a : -73*↑n≤i-↑t) :
    run (seed u s) t i=run (infinite u s) t i := by
  apply light_cone
  intro j lo _
  rw [seed,if_neg (by omega)]

end Rule30.Penta.Pivot
