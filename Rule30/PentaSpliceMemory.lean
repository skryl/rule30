import Rule30.PentaSpliceContinuous

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

variable {z : Tape} {i : Nat}

/-- When the new operand is zero, either mode acts by a permutation. -/
theorem Tape.live.distinct (h : z.live x i d) (g : z.live y i e) (a : d≠e)
    (quiet : ∀j,i≤j → (z.code j).2=false) (n : Nat) :
    (walk x n) 7 ≠ (walk y n) 7 ∧
    run (walk x n) 13 (-4) ≠ run (walk y n) 13 (-4) := by
  induction n generalizing i x y d e with
  | zero =>
    rw [base,base,record h,record g,(causal h.read).1,(causal g.read).1,quiet i (by omega)]
    simp [a]
  | succ n ih =>
    rw [tick,tick]
    refine ih (i:=i+1) (d:=op (z.code i).1 (z.code i).2 d)
      (e:=op (z.code i).1 (z.code i).2 e) (output h.read) (output g.read)
      ?_ (fun j l => quiet j (by omega))
    rw [quiet i (by omega)]
    cases k : (z.code i).1 <;> simp [op,result,a]

theorem Tape.remember (z : Tape) (d : Bool) (i n : Nat)
    (quiet : ∀j,i<j → (z.code j).2=false) :
    let event := 52+65*n
    let offset : Int := 27*↑(i+1+n:Nat)
    run (z.test d false i) event (7-offset) ≠ run (z.test d true i) event (7-offset) ∧
    run (z.test d false i) (event+13) (-4-offset) ≠
      run (z.test d true i) (event+13) (-4-offset) := by
  have t := (z.changed d false i).distinct (z.changed d true i)
    (by cases (z.code i).1 <;> decide) (fun j a => quiet j a) n
  simp only [position,walk,Recurrent.translate,←run_add] at t
  dsimp only
  rw [show (7:Int)-27*↑(i+1+n:Nat)=7-27*↑n-27*↑(i+1:Nat) by omega,
      show (-4:Int)-27*↑(i+1+n:Nat)= -4-27*↑n-27*↑(i+1:Nat) by omega,Nat.add_assoc]
  exact t

end Rule30.Penta.Splice
