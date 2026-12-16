import Rule30.PentaSpliceLead

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

def entry (x : Row) : Row := fun i => Recurrent.frame x 1 (i+3)

theorem lowBits (h : readyIn x p b d y) :
    Has (Recurrent.frame x 1) 0 3 (if b || d then 6 else 2) :=
  (lead h).2.replace (certified b d).2.1 (certified b d).2.2.2

theorem query (h : readyIn x p b d y) :
    entry x (-1)=(b || d) :=
  ((lowBits h) 2 (by decide)).symm.trans (by cases b <;> cases d <;> decide)

theorem fitted (h : readyIn x p b d y) :
    LeftEq (behind (entry x)) (short p y) := by
  have r : Has (short p y) (-18) 18 (key p false) := (ready (guard p) (rest y)).1
  intro i l
  rw [behind,entry,show i-1+3=i+2 by omega]
  by_cases e : i< -2
  · rw [(lead h).1 _ (by omega),west,Int.add_sub_cancel]
  have a := lowBits h
  rcases (show i= -2 ∨ i= -1 by omega) with rfl|rfl
  · exact (a 0 (by decide)).symm.trans ((show _=(key p false).testBit 16 by
      cases b <;> cases d <;> cases p <;> decide).trans (r 16 (by decide)))
  exact (a 1 (by decide)).symm.trans ((show _=(key p false).testBit 17 by
    cases b <;> cases d <;> cases p <;> decide).trans (r 17 (by decide)))



def set (x : Row) (c : Bool) : Row := fun i => if i= -1 then c else entry x i

theorem fed (h : readyIn x p b d y) (c : Bool) :
    LeftEq (set x c) (bundle p c y) ∧
    Has (set x c) 0 (n b d-3) (born b d >>> 3) := by
  constructor
  · apply arm _ (by rw [set,if_pos rfl])
    intro i l
    have f := fitted h i l
    rw [behind,set,if_neg (by omega)]
    exact f
  intro i l
  rw [set,if_neg (by omega),entry,Nat.testBit_shiftRight,(lead h).2 _ (by omega)]
  congr 1 <;> omega

theorem actual (h : readyIn x p b d y) :
    set x (b || d)=entry x := by
  funext i
  by_cases e : i= -1
  · rw [set,if_pos e,e,query h]
  rw [set,if_neg e]


end Rule30.Penta.Splice
