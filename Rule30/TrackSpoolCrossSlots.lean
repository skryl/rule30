import Rule30.TrackSpoolCrossRead

/-!
The X output slots. Every mark and every padding bit is read directly
from the current row. Each position is determined before the lane bit
or its incoming carry is known.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3600000

inductive Kind where
  | grow | blank | one
  deriving DecidableEq, Repr

namespace Kind
def double : Kind → Bool | grow => true | _ => false
def rank : Kind → Nat | grow => 0 | blank => 1 | one => 2
def lamp : Kind → Nat | grow => 5 | blank => 4 | one => 0
def on : Kind → Bool → Bool → Bool | grow => bright | blank => muted | one => small
def count (n : Nat) : Kind → Nat | grow => n*2 | blank => n | one => 1

theorem lit (v : Kind) {j : Nat} (l : j<(if v.double then 2 else 1)) (p b : Bool) :
    v.lamp+j<10 ∧ (display p b)[v.lamp+j]?=some (v.on p b) := by
  cases v <;> cases j with
  | zero => exact ⟨by decide,rfl⟩
  | succ j =>
    simp [double] at l <;> rw [show j=0 by omega] <;> exact ⟨by decide,rfl⟩

theorem size (v : Kind) (n : Nat) (h : 0<n) : v.count n≤n*2 := by
  cases v <;> simp only [count] <;> omega
end Kind

def pos (v : Kind) (i k : Nat) : Nat × Nat :=
  match Depth.mark false v.double k with
  | some j => (i,v.lamp+j)
  | none => (48*(3*i+v.rank)+k,1)

def slot (y : Row) (s : Nat) (z : Int) (r : Nat) (v : Kind) (i : Nat) :=
  trim ((List.range (Depth.span false v.double)).map fun k =>
    y (tag z r (pos v i k).1 (pos v i k).2+↑s))

def group (y : Row) (s : Nat) (z : Int) (r n : Nat) (v : Kind) :=
  (List.range (v.count n)).flatMap (slot y s z r v)

def sectionAt (y : Row) (s : Nat) (z : Int) (r n : Nat) :=
  group y s z r n .grow ++ group y s z r n .blank ++ group y s z r n .one

variable {x : Row} {s r n : Nat} {z : Int} {b p : Bool} {bs : Word}

theorem tile (h : Live x s z p r (b::bs)) (v : Kind) {i : Nat} (l : 144*(i+1)≤r) :
    slot (run x s) s z r v i=if v.on p b then Depth.unit false v.double else [] := by
  rw [slot,←Depth.code]
  apply congrArg trim
  apply List.map_congr_left
  intro k a
  have u := List.mem_range.mp a
  rw [pos]
  cases e : Depth.mark false v.double k with
  | none =>
    have m : v.rank≤2 := by cases v <;> decide
    have t : k<48 := by unfold Depth.span at u;split at u <;> split at u <;> omega
    have y := panel (i:=48*(3*i+v.rank)+k) h (by omega) 1 (by decide)
    exact (Option.some.inj (show some false=_ from y)).symm
  | some j =>
    have a : j<(if v.double then 2 else 1) := by
      split
      · exact Depth.bound u e
      · rename_i c
        simp [Depth.mark,c] at e
        omega
    obtain ⟨l',f⟩ := v.lit a p b
    have y := panel (i:=i) h (by omega) (v.lamp+j) l'
    rw [f] at y
    exact (Option.some.inj y).symm

theorem rows (h : Live x s z p r (b::bs)) (v : Kind) (l : 288*n≤r) (a : 0<n) :
    group (run x s) s z r n v=if v.on p b then
      Lanes.text true false (if v.double then letters (v.count n)
        else Choice.zeros (v.count n)) else [] := by
  have t := v.size n a
  rw [group,Depth.repeatBank _ (if v.on p b then Depth.unit false v.double else []) _
    (fun i w => tile h v (by omega))]
  cases v.on p b <;> simp only [Bool.false_eq_true,↓reduceIte,Depth.noBits,Depth.tiles]

theorem emit (h : Live x s z p r (b::bs)) (l : 288*n≤r) (a : 0<n) :
    sectionAt (run x s) s z r n=Lanes.text true false (Depth.writes n p b) := by
  rw [sectionAt,rows h _ l a,rows h _ l a,rows h _ l a]
  cases p <;> cases b <;> simp only [Kind.on,Kind.count,Kind.double,bright,muted,small,Depth.writes,
    Bool.false_eq_true,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,↓reduceIte,
    List.append_nil,List.nil_append] <;> rfl

end Rule30.TrackSpool.Cross
