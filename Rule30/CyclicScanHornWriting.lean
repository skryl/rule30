import Rule30.CyclicScanHornSource

/-! The two leading source blocks emit separate stored words. They follow p unconditional older 0010 blocks and q copies of the selected older block D(b). -/
namespace Rule30.CyclicScan.Horn
open CTS
open Symbol
set_option Elab.async false

def B (b : Bool) := if b then write else hold
def A (a : Bool) := if a then right else hold
def D (b : Bool) := if b then hold else zero
def H (a : Bool) := if a then left else zero
def keep (a : Bool) := if a then [right] else []
def blanks (b : Bool) (n : Nat) := if b then List.replicate n zero else []

def input (p q : Nat) (a b : Bool) :=
  B b::A a::(List.replicate p hold ++ List.replicate q (D b))
def line (p q : Nat) (a b : Bool) := go (input p q a b)
def first (p q : Nat) := 2+p+q
def second (p q : Nat) := first p q+1
def early (p q : Nat) := second p q+1+p
def late (p q : Nat) := early p q+(q+1)

theorem generated (a b : Bool) :
    out (B b)=[D b] ∧ out (A a)=[H a] ∧ out (D b)=blanks b 1 ∧ out (H a)=keep a :=
  by cases a <;> cases b <;> decide

theorem replicate (s : Symbol) (n : Nat) :
    List.replicate n s ++ [s]=List.replicate (n+1) s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,ih,←List.replicate_succ]

theorem one (p q : Nat) (a b : Bool) :
    line p q a b 1=A a::(List.replicate p hold ++ List.replicate (q+1) (D b)) := by
  change A a::((List.replicate p hold ++ List.replicate q (D b)) ++ out (B b))=_
  rw [(generated a b).1,List.append_assoc,replicate]

theorem two (p q : Nat) (a b : Bool) :
    line p q a b 2=List.replicate p hold ++ (List.replicate (q+1) (D b) ++ [H a]) := by
  change pop (line p q a b 1)=_
  rw [one,pop,(generated a b).2.1,List.append_assoc]

theorem add (v : List Symbol) (i j : Nat) :
    go v (i+j)=go (go v i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,go,ih,go]

theorem moveD (b : Bool) (i : Nat) (w : List Symbol) :
    go (List.replicate i (D b) ++ w) i=w ++ blanks b i := by
  induction i generalizing w with
  | zero => simp [go,blanks]
  | succ i ih =>
    conv => lhs;arg 2;rw [Nat.add_comm i 1]
    rw [add,List.replicate_succ,List.cons_append]
    change go ((List.replicate i (D b) ++ w) ++ out (D b)) i =_
    rw [(generated false b).2.2.1,List.append_assoc,ih,List.append_assoc]
    cases b <;> simp [blanks,List.replicate_succ]

end Rule30.CyclicScan.Horn
