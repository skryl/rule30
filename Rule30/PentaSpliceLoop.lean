import Rule30.PentaSpliceTape

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

variable {z : Tape} {i : Nat}

def Tape.live (z : Tape) (x : Row) (i : Nat) (d : Bool) :=
  Held x (z.store i) (state d)

theorem Tape.start (z : Tape) (d : Bool) : z.live (z.begin d) 0 d := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro j l
  rw [begin,if_neg (by omega),if_pos (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

theorem Tape.live.read (h : z.live x i d) :
    readyIn x (z.code i).1 (z.code i).2 d (z.store (i+1)) :=
  ⟨h.base.trans (z.supply i),h.data⟩

theorem step (x : Row) (n : Nat) : walk x (n+1)=turn (walk x n) := by
  funext j
  rw [turn,position,walk]
  congr 1 <;> omega

theorem Tape.runAt (z : Tape) (d : Bool) (i : Nat) :
    z.live (walk (z.begin d) i) i (z.stateAt d i) := by
  induction i with
  | zero => rw [base,stateAt];exact z.start d
  | succ i ih =>
    rw [step,stateAt]
    exact output ih.read

theorem Tape.live.fork (h : z.live x i d) (c : Bool) :
    z.live (fun j => run (edit x c) 52 (j-27)) (i+1) (result (z.code i).1 c) := by
  have a := accept h.read c
  rw [identify] at a
  unfold Recurrent.frame at a
  simp only [Recurrent.translate] at a
  rw [show (fun j => run (edit x c) 52 (j-27))=
      (fun j => run (edit x c) (13*4) (j-6*↑(4:Nat)-3)) by funext j;congr 1;omega]
  exact a


end Rule30.Penta.Splice
