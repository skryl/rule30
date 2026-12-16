import Rule30.PentaSpliceCode

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

def rest (y : Row) := Dense.load [140453,140453,140453] y
def short (p : Bool) (y : Row) := (segment p).load (rest y)
def behind (x : Row) : Row := fun i => x (i-1)

theorem arm (h : LeftEq (behind x) (short p y)) (k : x (-1)=c) :
    LeftEq x (bundle p c y) := by
  obtain ⟨a,t⟩ := readied (guard p) h
  have exactKey : (Dense.cmd (key p c)).Present x := by
    have f : Has (behind x) (-18) 18 (key p false) := a
    intro i l
    change i<19 at l
    change (key p c).testBit i=x (-19+i)
    by_cases u : i<18
    · have h' := f.replace (m:=18) (b:=key p c) (by decide)
        (by cases c <;> cases p <;> decide)
      rw [h' i u,behind,show (-18:Int)+i-1= -19+i by omega]
    rw [show i=18 by omega,show (-19:Int)+↑(18:Nat)= -1 by decide,k]
    cases p <;> cases c <;> decide
  have s := Dense.shielded (safe p c)
  have r := ready s (rest y)
  intro i l
  apply recover s (n:=(-i).toNat) exactKey r.1 _ i (by omega) l
  intro j _ v
  have z := t j v
  change run (fun i => x (i-1)) 13 (j+13-18)=_ at z
  rw [Recurrent.translate,show j+13-18-1=j+13-19 by omega] at z
  exact z.trans (r.2 j v).symm


end Rule30.Penta.Splice
