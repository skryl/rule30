import Rule30.PentaPivotTree

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}

def size (b : Bool) (s : Digit) := [10,9,8,8,10,11,8,8,6,12][5*b.toNat+s.val]!
def plan (b : Bool) (s : Digit) := Stride.parse
  ["33313","1133113","3313111","3111331","33331","33331","1133131","3131131","131113111","33313"][5*b.toNat+s.val]!

theorem certified (b : Bool) (s : Digit) :
    elapsed (plan b s)=13 ∧ 3≤size b s ∧
    checkSteps (born b (packet s)) (size b s) 27 (first b (packet s)) (plan b s)=true ∧
    agree 3 (born b (packet s)) (if flag b s then 6 else 2)=true := by
  decide +revert +kernel


theorem lead (h : Held x (deck b y) s) :
    LeftEq (Recurrent.frame x 1) (west y) ∧
    Has (Recurrent.frame x 1) 0 (size b s) (born b (packet s)) := by
  have k := Dense.shielded (q:=Five.code b)
    ((show ∀z : Bool,Dense.safe (Five.code z)=true by decide +kernel) b)
  obtain ⟨v,t⟩ := readied k h.base
  have z : Has x (-19) 19 (Five.code b) := v
  obtain ⟨t1,_,t2,_⟩ := certified b s
  have f := Stride.sound (z.append (m:=8) (b:=packet s) h.data) t2
  rw [t1] at f
  constructor
  · intro i l
    have g := t i l
    change run x 13 (i+13-19)=_ at g
    rw [show i+13-19=i-6 by omega] at g
    exact g
  intro i l
  rw [f i l,Recurrent.frame]
  congr 1 <;> omega

end Rule30.Penta.Pivot
