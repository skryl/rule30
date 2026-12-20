import Rule30.LampStopBorrowBoard

/-!
Little-endian arithmetic, including underflow. Every output bit and the
last borrow here denote individual raw cells of the one evolving board.
-/
namespace Rule30.LampStop.Borrow
open Diagonal.Packets (readAt)

def number : List Bool → Nat
  | [] => 0
  | q::w => q.toNat+2*number w

theorem bounded (w : List Bool) : number w<2^w.length := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons q w ih =>
    rw [number,List.length_cons,Nat.pow_succ]
    cases q <;> simp [Bool.toNat] <;> omega

theorem debit (g : Bool) (w : List Bool) :
    number (result g w)+g.toNat=number w+2^w.length*(last g w).toNat := by
  induction w generalizing g with
  | nil => simp [result,last,number]
  | cons q w ih =>
    have e := ih (carry g q)
    rw [result,number,number,last,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (2^w.length) 2,Nat.mul_assoc]
    cases g <;> cases q <;> simp [carry,Bool.toNat] at e ⊢ <;> omega

theorem underflow (g : Bool) (w : List Bool) :
    last g w=true ↔ g=true ∧ number w=0 := by
  induction w generalizing g with
  | nil => simp [last,number]
  | cons q w ih =>
    rw [last,ih,number]
    cases g <;> cases q <;> simp [carry,Bool.toNat] <;> omega

theorem no_borrow (w : List Bool) : result false w=w := by
  induction w with
  | nil => rfl
  | cons q w ih => simp [result,carry,ih]

theorem digit (g : Bool) (w : List Bool) (i : Nat) (l : i<w.length) :
    ((body g w)[2*i]'(by rw [body_length];omega)).2=(result g w)[i]'(by simpa) := by
  induction w generalizing g i with
  | nil => simp at l
  | cons q w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact ih (carry g q) i (by simpa using l)

theorem final_digit (g y : Bool) (w : List Bool) :
    (((g,y)::body g w)[2*w.length]'(by simp)).1=last g w := by
  induction w generalizing g y with
  | nil => rfl
  | cons q w ih =>
    exact ih (carry g q) (carry g q)

/-- At the end of each slot, the borrow is at the state site with the
chosen offset. The difference is on the second site one tick after entry. -/
structure Written (x : Row) (j : Int) (stride port : Nat) (g : Bool) (w : List Bool) : Prop where
  bit : ∀i (l : i<w.length), run x (stride*i+1) (j-↑(stride*i))=
    (result g w)[i]'(by simpa)
  flag : run x (stride*w.length) (j+↑port-↑(stride*w.length))=last g w

theorem written (j : Int) (x : Row) (g : Bool) (w : List Bool) :
    Written (load j x g w) j 2 0 g w := by
  constructor
  · intro i l
    have e := congrArg Prod.snd (output j x g w (2*i+1) (by rw [emit_length];omega))
    simp only [readAt,emit,List.getElem_cons_succ,digit _ _ _ l] at e
    rw [show j-↑(2*i:Nat)=j+1-↑(2*i+1:Nat) by omega]
    exact e
  · have e := congrArg Prod.fst (output j x g w (2*w.length) (by simp))
    simp only [readAt,emit,final_digit] at e
    rw [show j+↑(0:Nat)-↑(2*w.length:Nat)=j+1-↑(2*w.length:Nat)-1 by omega]
    exact e

theorem Written.zero {x : Row} {j : Int} {stride port : Nat} {w : List Bool}
    (h : Written x j stride port true w) :
    run x (stride*w.length) (j+↑port-↑(stride*w.length))=true ↔ number w=0 := by
  rw [h.flag,underflow];simp

end Rule30.LampStop.Borrow
