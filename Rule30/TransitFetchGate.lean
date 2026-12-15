import Rule30.TransitFetchKnown

/-!
An independent four-cell instruction. A match between two data
bits selects a controlled toggle. The comparison operands survive
the write literally. Every update on this interval is Rule 30.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)

structure Op where
  d : Bool
  p : Bool
  q : Bool
  g : Bool
  deriving DecidableEq

def Op.index (a : Op) :=
  a.d.toNat+2*a.p.toNat+4*a.q.toNat+8*a.g.toNat

def Op.write (a : Op) := a.d ^^ (a.g && (a.p == a.q))

def Port (x : Row) (j : Int) (a : Op) :=
  x j=a.d ∧ x (j+1)=a.p ∧ x (j+2)=a.q ∧ x (j+3)=a.g ∧
    x (j+4)=false ∧ x (j+5)=false ∧ x (j+6)=false ∧ x (j+7)=false

def Fired (x : Row) (j : Int) (a : Op) :=
  frame x 1 j=(a.d ^^ (a.p || a.q)) ∧
  frame x 1 (j+1)=(a.p ^^ (a.q || a.g)) ∧
  frame x 1 (j+2)=(a.q ^^ a.g) ∧
  frame x 2 j=a.write ∧ frame x 2 (j+1)=a.p ∧ frame x 2 (j+2)=a.q ∧
  frame x 2 (j+3)=a.g

variable {x : Row} {j : Int} {a : Op}

theorem applyGate (h : Port x j a) : Fired x j a := by
  rcases h with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  have one (z : Int) : frame x 1 z=localRule (x z) (x (z+1)) (x (z+2)) := by
    rw [HeadPilot.tick,Ruler.origin]
  simp only [Fired,Op.write,HeadPilot.tick x 1,one,Int.add_assoc,
    show (1:Int)+1=2 by decide,show (2:Int)+1=3 by decide,
    show (1:Int)+2=3 by decide, show (2:Int)+2=4 by decide,
    show (3:Int)+1=4 by decide,show (3:Int)+2=5 by decide,
    show (4:Int)+1=5 by decide,show (4:Int)+2=6 by decide,
    show (5:Int)+1=6 by decide,show (5:Int)+2=7 by decide,
    a0,a1,a2,a3,a4,a5,a6,a7]
  obtain ⟨d,p,q,g⟩ := a
  cases d <;> cases p <;> cases q <;> cases g <;> decide

end Rule30.Transit.Fetch
