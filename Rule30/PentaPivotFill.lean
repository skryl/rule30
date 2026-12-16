import Rule30.PentaPivotLead
import Rule30.PentaPivotTable

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}
theorem lowBits (h : Held x (deck b y) s) :
    Has (Recurrent.frame x 1) 0 3 (if flag b s then 6 else 2) :=
  (lead h).2.replace (certified b s).2.1 (certified b s).2.2.2

theorem query (h : Held x (deck b y) s) :
    Splice.entry x (-1)=(flag b s) :=
  ((lowBits h) 2 (by decide)).symm.trans (by cases flag b s <;> decide)

theorem fitted (h : Held x (deck b y) s) :
    LeftEq (behind (Splice.entry x)) (short y) := by
  have r : Has (short y) (-18) 18 (key false) := (ready guard (rest y)).1
  intro i l
  rw [behind,Splice.entry,show i-1+3=i+2 by omega]
  by_cases e : i< -2
  · rw [(lead h).1 _ (by omega),west,Int.add_sub_cancel]
  have a := lowBits h
  rcases (show i= -2 ∨ i= -1 by omega) with rfl|rfl
  · exact (a 0 (by decide)).symm.trans ((show _=(key false).testBit 16 by
      cases flag b s <;> decide).trans (r 16 (by decide)))
  exact (a 1 (by decide)).symm.trans ((show _=(key false).testBit 17 by
    cases flag b s <;> decide).trans (r 17 (by decide)))

theorem present (h : Held x (deck b y) s) (c : Bool) :
    LeftEq (pivot x c) (bundle c y) := by
  apply arm _ (by rw [pivot,Splice.set,if_pos rfl])
  intro i l
  rw [behind,pivot,Splice.set,if_neg (by omega)]
  exact fitted h i l

theorem certify (h : Held x (deck b y) s) (e : Bool) :
    Held (Recurrent.frame (pivot x (flag b s ^^ e)) 3) y (target b s e) :=
  sound h.base h.data (present h _) (valid b e s)

theorem physical (h : Held x (deck b y) s) :
    pivot x (flag b s)=Splice.entry x := by
  funext i
  by_cases e : i= -1
  · rw [pivot,Splice.set,if_pos e,e,query h]
  rw [pivot,Splice.set,if_neg e]

end Rule30.Penta.Pivot
