import Rule30.TwoSixValveALULatch

/-!
The arithmetic gate can start with either low bit. The target digit
differs from the sentinel 7 somewhere among the first three bits.
That suffices to hide the entire gate latency in the first alignment.
-/
namespace Rule30.Two.Six.Valve.ALU
open Ray.Field (Board Calibrated)
open Log (Holds address)
open Arithmetic (Tape)

variable {s : Board} {i n j : Nat} {v : Tape}

theorem later (h : Calibrated s) (e : 0<rounds s i v n) :
    1+rounds (s.after (2^i)) i v n=rounds s i v n := by
  let u := s.after (2^i)
  have g : Calibrated u := h.after _
  have a : rounds s i v n≤1+rounds u i v n := by
    apply first h
    intro j l
    rw [Nat.mul_add,Nat.mul_one,←Log.after_add]
    exact (matched g i v n).2 j l
  have q : rounds u i v n≤rounds s i v n-1 := by
    apply first g
    intro j l
    rw [show u=s.after (2^i) from rfl,Log.after_add,
      show 2^i+2^i*(rounds s i v n-1)=2^i*rounds s i v n by
        have y := Nat.mul_add (2^i) 1 (rounds s i v n-1)
        rw [Nat.mul_one,show 1+(rounds s i v n-1)=rounds s i v n by omega] at y
        exact y.symm]
    exact (matched h i v n).2 j l
  unfold u at *
  omega

theorem resume (h : Calibrated s) (e : 0<rounds s i v n) (l : j≤2^i) :
    continueAt (s.after j) i j v n=paint s i v n := by
  rw [continueAt,Log.after_add,Nat.add_sub_of_le l,paint,paint,←later h e,
    Nat.mul_add,Nat.mul_one,Log.after_add]

variable {w : List Nat} {o d a b c : Nat}

theorem resume_digit (h : Holds s o w) (g : d<7) (l : j≤2^(address o w.length)) :
    continueAt (s.after j) (address o w.length) j (Log.target d) 6=Log.write s o d := by
  have p : 0<rounds s (address o w.length) (Log.target d) 6 := by
    have t := (h.cost g).1
    rw [Log.delay,h.limit] at t
    exact Nat.pos_of_mul_pos_left t
  rw [resume h.good p l,Log.write,Log.delay,h.limit]
  rfl

theorem put_eq (h : Holds s o w) (l : 10≤address o w.length) (r : Head s) (mode : Mode)
    (u : a<6) (v : b<6) (z : c<6) : put s o mode a b c=Log.write s o (gate mode a b c) := by
  have t := timing r mode u v z
  have g := Nat.le_of_lt (room h l t)
  have d : gate mode a b c<7 := Nat.lt_trans (bounded mode u v) (by decide)
  have e := captured h.good r o mode u v z
  dsimp only at e
  simp only [put,Latch.push,e]
  simp only [hold,Latch.start,give,h.limit] at g ⊢
  exact resume_digit h d g

end Rule30.Two.Six.Valve.ALU
