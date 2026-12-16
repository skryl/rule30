import Rule30.PentaSpliceRun

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

variable {u v : Program}

def infinite (u : Program) (d : Bool) : Row := fun i =>
  if i<0 then load u (fun _ => false) i else (packet (state d)).testBit i.toNat

def seed (u : Program) (d : Bool) : Row := fun i =>
  if i< -92*↑u.length then false else infinite u d i

theorem finite (u : Program) (d : Bool) (i : Int)
    (l : i< -92*↑u.length ∨ 7<i) : seed u d i=false := by
  unfold seed
  split
  · rfl
  rw [infinite,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show packet (state d)<2^8 by cases d <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem setup (u : Program) (d : Bool) :
    Held (infinite u d) (load u (fun _ => false)) (state d) := by
  constructor
  · intro i hi;rw [infinite,if_pos hi]
  intro i _
  rw [infinite,if_neg (by omega),Int.zero_add,show (↑i:Int).toNat=i by omega]

theorem same {n t : Nat} {i : Int} (l : n≤u.length)
    (a : -92*↑n≤i-↑t) :
    run (seed u d) t i=run (infinite u d) t i := by
  apply light_cone
  intro j lo _
  rw [seed,if_neg (by omega)]


end Rule30.Penta.Splice
