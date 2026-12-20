import Rule30.LampStopBorrowArithmetic

/-!
Three input pairs per digit give a one-cell borrow at *every* boundary.
The middle output pair is the original operand and incoming borrow,
recovered from the preceding difference. No borrowed bit appears in
the fitted operand word.
-/
namespace Rule30.LampStop.Borrow.Single
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)

def program : List Bool → List Digit
  | [] => []
  | q::w => (q,q)::(false,q)::(q,q)::program w

def body : Bool → List Bool → List Digit
  | _,[] => []
  | g,q::w => (false,q ^^ g)::(q,g)::(false,carry g q)::body (carry g q) w

def emit (g : Bool) (w : List Bool) := (false,g)::body g w

def load (j : Int) (x : Row) (g : Bool) (w : List Bool) : Row :=
  setup j x (false,g) (program w)

theorem step (g q : Bool) :
    send (q,q) (false,g)=(false,q ^^ g) ∧
    send (false,q) (false,q ^^ g)=(q,g) ∧
    send (q,q) (q,g)=(false,carry g q) := by
  cases g <;> cases q <;> exact ⟨rfl,rfl,rfl⟩

@[simp] theorem program_length (w : List Bool) : (program w).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons q w ih => simp only [program,List.length_cons,ih];omega

theorem program_append (u w : List Bool) : program (u++w)=program u++program w := by
  induction u with
  | nil => rfl
  | cons q u ih => simp [program,ih]

@[simp] theorem body_length (g : Bool) (w : List Bool) : (body g w).length=3*w.length := by
  induction w generalizing g with
  | nil => rfl
  | cons q w ih => simp only [body,List.length_cons,ih];omega

@[simp] theorem emit_length (g : Bool) (w : List Bool) :
    (emit g w).length=3*w.length+1 := by simp [emit]

theorem emit_append (g : Bool) (u w : List Bool) :
    emit g (u++w)=emit g u++body (last g u) w := by
  unfold emit
  rw [List.cons_append]
  congr 1
  induction u generalizing g with
  | nil => rfl
  | cons q u ih => simp [body,last,ih]

theorem serial (g : Bool) (w : List Bool) : flow (false,g) (program w)=body g w := by
  induction w generalizing g with
  | nil => rfl
  | cons q w ih =>
    obtain ⟨a,b,c⟩ := step g q
    rw [program,flow,a,flow,b,flow,c,ih,body]

theorem execute {x : Row} {j : Int} {t : Nat} {g : Bool} {w : List Bool}
    (a : Reads x (j-1) t (program w)) (b : readAt x (j+1) t=(false,g)) :
    Reads x (j+1) t (emit g w) := by
  rw [emit,←serial g w]
  exact transmit a b

theorem input (j : Int) (x : Row) (g : Bool) (w : List Bool)
    (t : Nat) (l : t<(program w).length) :
    readAt (load j x g w) (j-1) t=(program w)[t] := by
  simpa using operands j x (false,g) (program w) t l

theorem output (j : Int) (x : Row) (g : Bool) (w : List Bool)
    (t : Nat) (l : t<(emit g w).length) :
    readAt (load j x g w) (j+1) t=(emit g w)[t] := by
  simpa using execute (operands j x (false,g) (program w))
    (ports j x (false,g) (program w)) t l

theorem replace (j : Int) (x : Row) (g : Bool) (w : List Bool) (b : Bool) :
    put (load j x g w) (j+1) b=load j x b w := by
  funext i
  by_cases h : i=j+1
  · subst i;simp [load,put,setup,show ¬j+1<j by omega,show j+1≠j by omega]
  simp [load,put,setup,h]

theorem finite (j : Int) (x : Row) (g : Bool) (w : List Bool)
    (i : Int) (h : i<j-6*↑w.length ∨ j+1<i) :
    load j x g w i=x i :=
  outside j x _ _ i (by rw [program_length];omega)

theorem digit (g : Bool) (w : List Bool) (i : Nat) (l : i<w.length) :
    ((body g w)[3*i]'(by rw [body_length];omega)).2=(result g w)[i]'(by simpa) := by
  induction w generalizing g i with
  | nil => simp at l
  | cons q w ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (carry g q) i (by simpa using l)

theorem final_pair (g : Bool) (w : List Bool) :
    (emit g w)[3*w.length]'(by simp)=(false,last g w) := by
  induction w generalizing g with
  | nil => rfl
  | cons q w ih => exact ih (carry g q)

theorem report {x : Row} {j : Int} {g : Bool} {w : List Bool}
    (h : Reads x (j+1) 0 (emit g w)) : Written x j 3 1 g w := by
  constructor
  · intro i l
    have e := congrArg Prod.snd (h (3*i+1) (by rw [emit_length];omega))
    simp only [Nat.zero_add,readAt,emit,List.getElem_cons_succ,digit _ _ _ l] at e
    rw [show j-↑(3*i:Nat)=j+1-↑(3*i+1:Nat) by omega]
    exact e
  · have e := congrArg Prod.snd (h (3*w.length) (by simp))
    rw [Nat.zero_add,readAt,final_pair] at e
    exact e

theorem written (j : Int) (x : Row) (g : Bool) (w : List Bool) :
    Written (load j x g w) j 3 1 g w :=
  report (execute (operands j x (false,g) (program w)) (ports j x (false,g) (program w)))

end Rule30.LampStop.Borrow.Single
