import Rule30.HiddenTileHollyNineSevenEdit

/-! A fixed five-rule cyclic tag system. The old records ahead of
a generated daughter are all renewed before she becomes the head.
An extra one in the daughter eventually drains the whole queue. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)

def P : Word := [true,false,false,false,false]
def X : Word := [false,true,false,false,false]
def Y : Word := [false,false,true,false,false]
def B : Word := [false,false,false,true,false]
def W : Word := [false,false,false,false,true]
def Z : Word := [false,false,true,true,false]
def O : Word := [false,false,false,false,false]

def source : CTS.Program := ⟨5,by decide,fun j => [P,Y,X,[false],Z][j.val]!⟩

def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ copies w n

def zeros (n : Nat) := copies [false] n

def pads (d : Nat) := 5*d+8
def span (d : Nat) := pads d+1

theorem copies.length (w : Word) (n : Nat) : (copies w n).length=w.length*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem copies.back (w : Word) (n : Nat) : copies w (n+1)=copies w n ++ w := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    conv => lhs;rw [copies,ih]
    conv => rhs;lhs;rw [copies]
    rw [List.append_assoc]

theorem rotate (n : Nat) :
    false::(copies P n ++ Y)=copies X n ++ B ++ [false] ∧
    false::(copies Y n ++ [false])=copies B n ++ [false,false] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [copies,List.append_assoc]
    exact ⟨congrArg (X ++ ·) (by simpa [List.append_assoc] using ih.1),
      congrArg (B ++ ·) ih.2⟩

def consume (w : Word) := takeOne Z (takeOne [false] (takeOne X (takeOne Y (takeOne P w))))

theorem rules (n r : Nat) (l : r<5) :
    table source (5*n+r)=[P,Y,X,[false],Z][r]! := by
  change [P,Y,X,[false],Z][(5*n+r)%5]! = _
  rw [show (5*n+r)%5=r by omega]

theorem five (w : Word) (k : Nat) :
    line source w (5*(k+1))=consume (line source w (5*k)) := by
  rw [Nat.mul_succ,tick,tick,tick,tick,tick,rules _ 4 (by decide),
    rules _ 3 (by decide),rules _ 2 (by decide),rules _ 1 (by decide),show table source (5*k)=_ from rules k 0 (by decide)]
  rfl

theorem popP (w : Word) : consume (P++w)=w++P := by
  simp [consume,P,takeOne]
theorem popX (w : Word) : consume (X++w)=w++Y := by
  simp [consume,X,takeOne]
theorem popY (w : Word) : consume (Y++w)=w++X := by
  simp [consume,Y,takeOne]
theorem popB (w : Word) : consume (B++w)=w++[false] := by
  simp [consume,B,takeOne]
theorem popW (w : Word) : consume (W++w)=w++Z := by
  simp [consume,W,takeOne]
theorem popZ (w : Word) : consume (Z++w)=w++X++[false] := by
  simp [consume,Z,takeOne]
theorem popO (w : Word) : consume (O++w)=w := rfl

theorem zeros.next (n : Nat) : zeros (n+1)=zeros n++[false] := by
  exact copies.back [false] n

theorem zeros.five (n : Nat) : zeros (5+n)=O++zeros n := by
  rw [Nat.add_comm]
  rfl

end Rule30.ForwardLoom.Bobbin
