import Rule30.CompassBellCrestTempoFieldCarryArcoWindow

/-! Each launch reads its operand at the cursor. The third launcher takes its selector from the adjacent site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


def selector (x : Row) := if header x=3 then x 1 else x 0
def report (a : Bool) : Int := if a then -2 else -32
def first (s : Bool) (j : Nat) := if j=2 then s else !s
def second (j : Nat) := decide (j=0)

def PairAt (r : Nat → Row) (k t : Nat) (a b : Bool) :=
  header (camera r k t)≠0 ∧ selector (camera r k t)=a ∧
    camera r k (t+delay a) 0=b ∧ camera r k (t+delay a) (report a)=(a&&b)

variable {x : Row} {r : Nat → Row} {s e f : Bool} {k t j : Nat}

theorem pattern (s : Bool) : ∀j : Fin 3,
    let t := slot j.val
    let a := first s j.val
    let b := second j.val
    data s t (if j.val=2 then 0 else 1)=a ∧
    data s (t+delay a) 1=b ∧ data s (t+delay a) (if a then 3 else 33)=(a&&b) := by
  cases s <;> decide +kernel

theorem known (j : Nat) (l : j<3) :
    slot j≤15 ∧ which (slot j)=j+1 ∧ (j=2 → 10≤slot j) ∧ (10≤slot j ∨ j=0) := by
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl <;> decide

theorem values (l : j<3) (p : Window r s k (slot j))
    (q : Window r s k (slot j+delay (first s j))) :
    PairAt r k (slot j) (first s j) (second j) := by
  obtain ⟨u,v,b,_⟩ := known j l
  have d := Carry.date (first s j)
  have h := (p.flags (by omega)).1.trans v
  obtain ⟨a,w,m⟩ := pattern s ⟨j,l⟩
  dsimp only at a w m
  refine ⟨by omega,?_,?_,?_⟩
  · rw [selector,h]
    by_cases g : j=2
    · rw [if_pos (by omega)]
      rw [if_pos g] at a
      exact (p.read (i:=0) (by omega) (by decide) (by omega)).trans a
    rw [if_neg (by omega)]
    rw [if_neg g] at a
    exact (p.read (i:=1) (by omega) (by decide) (by omega)).trans a
  · exact (q.read (i:=1) (by omega) (by decide) (by omega)).trans w
  rw [report,show (if first s j then (-2:Int) else -32)=1-↑(if first s j then 3 else 33 : Nat) by
    cases first s j <;> decide]
  exact (q.read (by omega) (by split <;> omega) (by split <;> omega)).trans m

theorem pairs (h : Stable x s) (k : Nat) (l : j<3) :
    PairAt (run x) k (slot j) (first s j) (second j) :=
  values l (regular h _ _) (regular h _ _)

theorem switched (h : Stable x false) (g : e≠f) (l : j<3) (b : 0<k ∨ 0<j) :
    PairAt (trace x e f) k (slot j) (first true j) (second j) := by
  have q := (known j l).2.2.2
  exact values l (edited h g (by omega)) (edited h g (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
