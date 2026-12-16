import Rule30.QueueDialCursorReturn

/-! Two scans compare the spatial order of genuine mismatches against the same fixed template. Their western endpoint becomes the next cursor. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
local notation "unitClock" => Portico.unit
def order (cap : Int) (x y base : Row) (next : Int) (b : Bool) :=
  ∃i k,seek cap x base i ∧ seek cap y base k ∧ next=min i k ∧ b=decide (i<k)

def read (cap h : Int) (x base : Row) (t : Nat) (next : Int) (b : Bool) :=
  ∃u v,beats cap h x base 4 u ∧ beats cap h (frame x u) base 2 v ∧
    order cap (frame x u) (frame x (u+v)) base next b ∧ t=u+v

def pop (cap h : Int) (x base : Row) (t : Nat) (next : Int) (b : Bool) :=
  ∃u v,read cap h x base u next b ∧ first cap next (frame x u) base v ∧ t=u+v

variable (q : Clock) (j : Nat) (w : Word)
def atFour (j : Nat) (b : Bool) := if b then j+3 else j+2
def atSix (j : Nat) (b : Bool) := if b then j+2 else j+3

theorem early (b : Bool) (i : Int) :
    seek q.d (q.row (release (j+1) (b::w)+2^(j+1)*4)) q.x i ↔
      i=q.tap (atFour j b) := by
  have e : release (j+1) (b::w)+2^(j+1)*4=
      0+2^(atFour j b)*(2*(if b then 1+body w else 2+2*body w)+1) := by
    rw [release,body,←Nat.mul_add,Nat.zero_add,atFour]
    cases b
    · rw [if_neg (by decide),if_neg (by decide),Nat.pow_succ _ (j+1),Nat.mul_assoc]
      congr 1;simp;omega
    rw [if_pos rfl,if_pos rfl,show j+3=j+1+2 by omega,Nat.pow_add _ (j+1) 2,Nat.mul_assoc]
    congr 1;simp;omega
  rw [e,←q.zero]
  exact found q _ (detect q ..) _

theorem late (b : Bool) (i : Int) :
    seek q.d (q.row (release (j+1) (b::w)+2^(j+1)*6)) q.x i ↔
      i=q.tap (atSix j b) := by
  have e : release (j+1) (b::w)+2^(j+1)*6=
      0+2^(atSix j b)*(2*(if b then 3+2*body w else 1+body w)+1) := by
    rw [release,body,←Nat.mul_add,Nat.zero_add,atSix]
    cases b
    · rw [if_neg (by decide),if_neg (by decide),show j+3=j+1+2 by omega,Nat.pow_add _ (j+1) 2,Nat.mul_assoc]
      congr 1;simp;omega
    rw [if_pos rfl,if_pos rfl,Nat.pow_succ _ (j+1),Nat.mul_assoc]
    congr 1;simp;omega
  rw [e,←q.zero]
  exact found q _ (detect q ..) _

theorem ordered (b c : Bool) (i : Int) :
    let a := release (j+1) (b::w)
    order q.d (q.row (a+2^(j+1)*4)) (q.row (a+2^(j+1)*6)) q.x i c ↔
    i=q.tap (j+3) ∧ c=b := by
  have g := q.decrease (j+2)
  simp only [order,early,late,exists_eq_left]
  cases b <;> simp [atFour,atSix,Int.min_eq_left (Int.le_of_lt g),
    Int.min_eq_right (Int.le_of_lt g),g,Int.not_lt.mpr (Int.le_of_lt g)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
