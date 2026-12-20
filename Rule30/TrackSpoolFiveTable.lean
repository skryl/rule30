import Rule30.TrackSpoolSecondBoard

/-! The complete reachable table on the plain 24-row transfer.
The first three counts remain distinct. Starting with count three,
the state alternates between three and four. All-live, parity and
the second phase for counts through four appear on separate sites. -/
namespace Rule30.TrackSpool.Five
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 12500000
set_option maxRecDepth 5000

inductive Count where
  | zero | one | two | three | four
  deriving Repr, DecidableEq

namespace Count
def val : Count → Nat | zero => 0 | one => 1 | two => 2 | three => 3 | four => 4
def label : Nat → Count
  | 0 => zero
  | 1 => one
  | 2 => two
  | n+3 => if n%2=0 then three else four
def next : Count → Count
  | zero => one | one => two | two => three | three => four | four => three
def move (u : Count) (b : Bool) := if b then u else u.next
def clear (u : Count) := decide (u=zero)
def odd (u : Count) := decide (u=one ∨ u=three)
def second (u : Count) := decide (u=zero ∨ u=three ∨ u=four)

theorem step (n : Nat) (b : Bool) :
    (label n).move b=label (n+(if b then 0 else 1)) := by
  cases b
  · match n with
    | 0 | 1 | 2 => rfl
    | n+3 =>
      rw [move,if_neg Bool.false_ne_true,label,if_neg Bool.false_ne_true,show n+3+1=n+1+3 by omega,
        label]
      split <;> split <;> first | rfl | omega
  rfl

theorem fresh (n : Nat) : (label n).clear=decide (n=0) := by
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 => rw [label,decide_eq_false (by omega)];split <;> rfl

theorem parity (n : Nat) : (label n).odd=decide (n%2=1) := by
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 =>
    rw [label]
    split
    · rw [decide_eq_true (by omega)];rfl
    rw [decide_eq_false (by omega)];rfl
end Count

def entry : Count → Cross.Column
  | .zero => Second.entry .none
  | .one => Second.entry .one
  | .two => Second.entry .two
  | .three => Second.triple [0,2,1,2,2,1,2,0,2,0,2,1,2,1,2,1,0,2,2,1,0,2,2,1]
  | .four => Second.triple [2,2,1,0,2,2,1,0,0,2,2,1,2,1,2,0,2,2,2,2,1,2,0,0]
def vector (v : List Nat) : Word := v.map (fun b => decide (b=1))
def panel : Count → Word
  | .zero => vector [1,0,0,1,1,1,0,0,1,1,1,0,0,1,1,1,0,0,1,1]
  | .one => vector [1,0,1,1,1,0,1,1,0,0,0,1,1,1,0,0,0,1,0,0]
  | .two => vector [0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,1,0,1,1]
  | .three => vector [0,0,1,0,0,1,0,1,1,1,0,1,1,0,0,0,1,1,1,0]
  | .four => vector [1,0,1,0,0,0,1,0,1,1,0,0,0,1,0,1,0,0,0,0]
def burst (u : Count) (b : Bool) := (cross (entry u) (Second.core b)).2

theorem hold (u : Count) : cross (entry u) Second.stock=(entry u,panel u) := by
  cases u <;> decide +kernel

theorem process (u : Count) (b : Bool) :
    cross (entry u) (Second.core b)=(entry (u.move b),burst u b) := by
  cases u <;> cases b <;> decide +kernel

theorem marks (u : Count) :
    (panel u)[1]?=some false ∧ (panel u)[7]?=some u.odd ∧
    (panel u)[8]?=some u.second ∧ (panel u)[14]?=some u.clear := by
  cases u <;> decide

theorem singles (u : Count) (b : Bool) :
    (burst u b)[21]?=some (decide (u=.one) && !b) ∧
    (burst u b)[41]?=some (decide (u=.three) && !b) := by
  cases u <;> cases b <;> decide +kernel

theorem length (u : Count) : (panel u).length=20 := by cases u <;> rfl

end Rule30.TrackSpool.Five
