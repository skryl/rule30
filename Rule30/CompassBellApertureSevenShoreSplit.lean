import Rule30.CompassBellApertureSevenShoreCode

namespace Rule30.Watched.Control.Seven.Edge.Shore
open Well (scanner Token cells copyTo)
open Scan (binary)

def header (k : Nat) :=
  cells (Scan.period k) (fun i => Token.kc (Scan.stage 0 i))++[Token.sc]

def beforeTape (k n : Nat) := (scanner machine).encode (header k++
  cells (2*n+3) (fun i => copyTo 28 (binary (decide (i=0)) true)))

def afterTape (m : Nat) := (scanner machine).encode (
  cells (2*m+3) (fun i => copyTo 28 (binary (decide (i=2*m)) false))++[Token.ec 28])

def input (k n m : Nat) := tape (pair n m) (2*n) (extent n m) k

theorem unbroken (n m i : Nat) (h : i<2*n+3) :
    line (pair n m) (2*n) i=binary (decide (i=0)) true := by
  rw [line,pair,decide_eq_true (by omega : i≤2*n+2)]
  by_cases e : i=0
  · subst i
    rw [if_pos (by omega),stripe,decide_eq_true (by omega)]
    rfl
  rw [if_neg (by omega),decide_eq_false (by omega),decide_eq_false e]

theorem marker (n m i : Nat) :
    line (pair n m) (2*n) (2*n+3+i)=binary (decide (i=2*m)) false := by
  rw [line,pair,decide_eq_false (by omega : ¬2*n+3+i≤2*n+2),if_neg (by omega)]
  simp only [show (↑(2*n+3+i:Nat):Int)-↑(2*n:Nat)=2*↑m+3 ↔ i=2*m by omega]

theorem layout (k n m : Nat) : input k n m=beforeTape k n++afterTape m := by
  let x := line (pair n m) (2*n)
  let f i := copyTo 28 (x i)
  have e : cells (2*n+3) f=cells (2*n+3)
      (fun i => copyTo 28 (binary (decide (i=0)) true)) :=
    Well.cellsEq (fun i h => congrArg (copyTo 28) (unbroken _ _ _ h))
  have v : cells (2*m+3) (fun i => f (2*n+3+i))=cells (2*m+3)
      (fun i => copyTo 28 (binary (decide (i=2*m)) false)) :=
    Well.cellsEq (fun i _ => congrArg (copyTo 28) (marker _ _ _))
  unfold input tape Well.board Well.first
  change (scanner machine).encode (header k++cells (extent n m) f++[Token.ec 28])=_
  rw [show extent n m=2*n+3+(2*m+3) by unfold extent;omega,Well.splitCells,e,v]
  simp only [beforeTape,afterTape,Tag.Table.encode,List.flatMap_append,List.append_assoc]

theorem physical (k n m : Nat) : detects (input k n m) ↔ m≤n := by
  rw [detects,input,(fit n m).encoded]
  exact (prepared n m).test

theorem marked {k n m : Nat} (h : extent n m≤2^k) : reaches (input k n m) ↔ m≤n := by
  rw [input,(fit n m).correct h]
  exact physical _ _ _

end Rule30.Watched.Control.Seven.Edge.Shore
