import Rule30.CompassBellApertureSevenShoalPath

namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (Token copyTo cells)
open Tag (Bits)

def header (k : Nat) :=
  cells (Scan.period k) (fun i => Token.kc (Scan.stage 0 i))++[Token.sc]

def commands (k : Nat) (cs : List Nat) : Bits :=
  table.encode (header k++cells (length cs+2) (fun i =>
    copyTo (labels 0 i) (line control (installed cs 0) (length cs) i)))

def payload (x : Nat) : Bits :=
  table.encode (cells (4+x.log2) (fun j =>
    copyTo 28 (store control (x.testBit j) (decide (j=0))))++[Token.ec 28])

theorem left (cs : List Nat) (x i : Nat) (a : i<length cs+2) :
    line control (installed cs x) (length cs) i=line control (installed cs 0) (length cs) i := by
  simp only [line,installed,shift,launch,build,if_pos (by omega : (i:Int)-↑(length cs)-1≤0)]

theorem right (cs : List Nat) (x j : Nat) :
    line control (installed cs x) (length cs) (length cs+2+j)=
      store control (x.testBit j) (decide (j=0)) := by
  rw [line,installed,shift,launch,show (↑(length cs+2+j:Nat):Int)-↑(length cs)-1=1+↑j by omega,
    Control.right]
  simp only [show length cs+2+j≤length cs+2 ↔ j=0 by omega]

theorem layout (k : Nat) (cs : List Nat) (x : Nat) :
    input k cs x=commands k cs++payload x := by
  let y := line control (installed cs x) (length cs)
  let f (i : Nat) := copyTo (labels 0 i) (y i)
  have e : cells (length cs+2) f=cells (length cs+2) (fun i =>
      copyTo (labels 0 i) (line control (installed cs 0) (length cs) i)) :=
    Well.cellsEq (fun i h => congrArg (copyTo _) (left cs x i h))
  have v : cells (4+x.log2) (fun j => f (length cs+2+j))=
      cells (4+x.log2) (fun j => copyTo 28 (store control (x.testBit j) (decide (j=0)))) := by
    apply Well.cellsEq
    intro j _
    simp only [f,y]
    rw [right,labels,if_neg (by omega)]
  unfold input board first
  change table.encode (header k++cells (extent cs x) f++[Token.ec 28])=_
  rw [show extent cs x=length cs+2+(4+x.log2) by unfold extent;omega,Well.splitCells,e,v]
  simp only [commands,payload,Tag.Table.encode,List.flatMap_append,List.append_assoc]

end Rule30.Watched.Control.Seven.Edge.Shoal
