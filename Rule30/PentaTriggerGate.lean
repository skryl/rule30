import Rule30.PentaFixed

namespace Rule30.Penta.Trigger
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
set_option Elab.async false
variable {P u v w a b i j : Tape} {q : Bool} {k n : Nat}

/-- Check an arbitrary change of write phases without running the program. -/
def pass : Tape → Tape → Tape → Bool
  | [],[],w => w.isEmpty
  | p::i,r::j,w =>
    let s := send [] p w
    clean w && s.write==r && pass i j s.ones
  | _,_,_ => false

theorem valid (P : Tape) (h : pass i j w=true) : Maps P i j w [] := by
  induction i generalizing j w with
  | nil =>
    cases j with
    | nil =>
      have f : w=[] := List.isEmpty_iff.mp h
      rw [f];exact Maps.blank _ _
    | cons => contradiction
  | cons p i ih =>
    cases j with
    | nil => contradiction
    | cons r j =>
      rw [pass,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at h
      apply Maps.cons _ (ih h.2)
      rw [independent _ _ _ h.1.1]
      exact congrArg (fun q => ForwardLoom.Bobbin.Fifo.State.mk q (send [] p w).ones) h.1.2

def opening (q : Bool) : Tape := if q then [0,0,3,3] else [0,3,1,0]
def closing (q : Bool) : Tape := if q then [0,3,3,0] else [3,1,0,0]
def left : Tape := [0,0,0,1,3,0,1]
def right : Tape := [3,3,3,0,0,1,0,0,3,0,0,1,1,0,1,3,1,1,3]
def middle (u v : Tape) := left ++ choose u v ++ right
def optional (q : Bool) (d : Digit) : Tape := if q then [d] else []
def load (q : Bool) (u v : Tape) := optional q 1 ++ middle u v

theorem fire (P u v : Tape) (q : Bool) :
    turns P ⟨0,load q u v⟩ 4=⟨0,if q then v else u⟩ := by
  have h : Maps P (opening q) (signal q) (optional q 1++left) [] := by
    apply valid;cases q <;> decide +kernel
  have f : Maps P (signal q) (closing q) right [] := by
    apply valid;cases q <;> decide +kernel
  have e := (h.join (select P q u v)).join f
  rw [List.nil_append,List.append_nil,List.append_assoc,List.append_assoc] at e
  have y := e.run (p:=0) (q:=0) (by cases q <;> rfl)
  rwa [show (opening q).length=4 by cases q <;> rfl] at y

theorem advance (P : Tape) (s : State) (k : Nat) :
    drains P s ↔ drains P (turns P s k) := by
  constructor
  · rintro ⟨n,t⟩
    refine ⟨n,?_⟩
    rw [←turns.add,Nat.add_comm,turns.add]
    generalize turns P s n=z at *
    induction k with
    | zero => exact t
    | succ k ih =>
      rw [turns,turn,ih,send]
  rintro ⟨n,h⟩
  exact ⟨k+n,by rwa [turns.add]⟩

end Rule30.Penta.Trigger
