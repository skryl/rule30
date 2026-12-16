import Rule30.ForwardLoomBraidTrioChecks

/-! A read stores its output and a fresh control pin in a nine-cell
packet. A second operation transports both into an eleven-cell station
and supplies one further control pin. -/
namespace Rule30.ForwardLoom.Braid.Trio
open Routing (Op)
open Routing.Op (LeftEq readied)
open Relay (act)

def readRow (x : Row) := view (run x 15) (-7)
def resetRow (x : Row) := view (run x 12) (-10)
def next (x : Row) := view (run x 27) (-17)
def instruction (m : Mode) (p s : Bool) (y : Row) := (readGate m p).load ((rebuild s).load y)

variable {x y : Row} {a b c d p s : Bool} {m : Mode}

theorem read (l : LeftEq x ((readGate m p).load y)) (h : Holds x a b c) :
    LeftEq (readRow x) y ∧ Block (readRow x) (live (eval m a b c) p) := by
  obtain ⟨cmd,k⟩ := readied (safeRead m p) l
  have eq : (readGate m p).turn x=readRow x := by
    funext i
    change run x 15 (i+15-22)=run x 15 (-7+i)
    congr 1
    omega
  rw [←eq]
  exact ⟨k,act (k:=6) cmd h (by change 9+2*15≤22+(11+6);decide) (reads _ _ _ _ _)⟩

theorem reset (l : LeftEq x ((rebuild s).load y)) (h : Block x (live d p)) :
    LeftEq (resetRow x) y ∧ Holds (resetRow x) d p s := by
  obtain ⟨cmd,k⟩ := readied (safeWrite s) l
  have eq : (rebuild s).turn x=resetRow x := by
    funext i
    change run x 12 (i+12-22)=run x 12 (-10+i)
    congr 1
    omega
  rw [←eq]
  exact ⟨k,act (k:=4) cmd h (by change 11+2*12≤22+(9+4);decide) (writes _ _ _)⟩

theorem combine (z : Row) : resetRow (readRow z)=next z := by
  funext i
  rw [resetRow,readRow,view_run,view,view,next,view,←run_add]
  congr 1 <;> omega

theorem regenerate (l : LeftEq x (instruction m p s y)) (h : Holds x a b c) :
    LeftEq (next x) y ∧ Holds (next x) (eval m a b c) p s := by
  obtain ⟨j,k⟩ := read (m:=m) (p:=p) (y:=(rebuild s).load y) l h
  rw [←combine]
  exact reset j k

end Rule30.ForwardLoom.Braid.Trio
