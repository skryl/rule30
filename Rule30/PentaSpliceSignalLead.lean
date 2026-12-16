import Rule30.PentaSpliceSignalKey

/-! On a live pair the new instruction is armed by b OR d,
on an empty tape by zero. The surrounding strip distinguishes
an empty tape from a live pair with a low wire. -/
namespace Rule30.Penta.Splice.Signal
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d : Bool} {s : Option Bool}

def Ready (x : Row) (b : Bool) (s : Option Bool) (y : Row) := Held x (deck b y) (before b s)
def born (b : Bool) (s : Option Bool) := evolve (Drive.beginBits b (before b s)) 13
def width (b : Bool) (s : Option Bool) := (s.map (Splice.n b)).getD 8
def plan (s : Option Bool) := Stride.parse (if s.getD false then "31333" else "13333")

theorem certified (b : Bool) (s : Option Bool) :
    elapsed (plan s)=13 ∧ 3≤width b s ∧
    checkSteps (born b s) (width b s) 27 (Drive.beginBits b (before b s)) (plan s)=true ∧
    agree 3 (born b s) (if wire b s then 6 else 2)=true := by
  cases s <;> decide +revert +kernel

theorem lead (h : Ready x b s y) :
    LeftEq (Recurrent.frame x 1) (west b y) ∧
    Has (Recurrent.frame x 1) 0 (width b s) (born b s) := by
  have k := Dense.shielded (q:=Five.code b)
    ((show ∀z : Bool,Dense.safe (Five.code z)=true by decide +kernel) b)
  obtain ⟨v,t⟩ := readied k h.base
  have z : Has x (-19) 19 (Five.code b) := v
  obtain ⟨t1,_,t2,_⟩ := certified b s
  have f := Stride.sound (z.append (m:=8) (b:=packet (before b s)) h.data) t2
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

theorem lowBits (h : Ready x b s y) :
    Has (Recurrent.frame x 1) 0 3 (if wire b s then 6 else 2) :=
  (lead h).2.replace (certified b s).2.1 (certified b s).2.2.2

theorem query (h : Ready x b s y) : entry x (-1)=wire b s :=
  ((lowBits h) 2 (by decide)).symm.trans (by cases wire b s <;> decide)

theorem fitted (h : Ready x b s y) :
    LeftEq (behind (entry x)) (short b y) := by
  have r : Has (short b y) (-18) 18 (key b false) :=
    (ready (guard b) (Dense.load (tail b) y)).1
  intro i l
  rw [behind,entry,show i-1+3=i+2 by omega]
  by_cases e : i< -2
  · rw [(lead h).1 _ (by omega),west,Int.add_sub_cancel]
  have a := lowBits h
  rcases (show i= -2 ∨ i= -1 by omega) with rfl|rfl
  · exact (a 0 (by decide)).symm.trans ((show _=(key b false).testBit 16 by
      cases wire b s <;> cases b <;> decide).trans (r 16 (by decide)))
  exact (a 1 (by decide)).symm.trans ((show _=(key b false).testBit 17 by
    cases wire b s <;> cases b <;> decide).trans (r 17 (by decide)))

theorem fed (h : Ready x b s y) (c : Bool) :
    LeftEq (set x c) (bundle b c y) ∧
    Has (set x c) 0 (width b s-3) (born b s >>> 3) := by
  constructor
  · apply arm _ (by rw [set,if_pos rfl])
    intro i l
    have f := fitted h i l
    rw [behind,set,if_neg (by omega)]
    exact f
  intro i l
  rw [set,if_neg (by omega),entry,Nat.testBit_shiftRight,(lead h).2 _ (by omega)]
  congr 1 <;> omega

theorem actual (h : Ready x b s y) : set x (wire b s)=entry x := by
  funext i
  by_cases e : i= -1
  · rw [set,if_pos e,e,query h]
  rw [set,if_neg e]

end Rule30.Penta.Splice.Signal
