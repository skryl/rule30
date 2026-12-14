import Rule30.CompassWindow
import Rule30.RawSensor

/-!
The previous count and switch produce a bit on ray −1. The sites
on its left at that tick may be prescribed in advance, with the same
initial choices for every supported count.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Ruler
open Dispatch (makeColumn)
open Motion (Tape)

def delay (q : Nat) := 10*probe q
def start (q : Nat) := delay q+1

def high (q c : Nat) := decide (9*q+3<c)
def answer (d : Bool) (q c : Nat) := d ^^ high q c

def signals (d : Bool) (q : Nat) (y : Tape) : Nat → Nat → Bool
  | 0 => fun t => stock t 0
  | 1 => fun t => stock t (-1) ^^ d
  | n+2 => makeColumn (start q) (y n)
      (signals d q y (n+1)) (signals d q y n)

def source (d : Bool) (q c : Nat) (y : Tape) : Row := fun j =>
  if j< -1 then signals d q y (-j).toNat 0
  else seed (fun _ => d) c j

theorem source.fixed (d : Bool) (q c k : Nat) (y : Tape) (j : Int) (lt : j<0) :
    source d q c y j=source d q k y j := by
  rw [source,source]
  split
  · rfl
  exact seed.left _ _ _ _ lt

theorem source.tail (d : Bool) (q c : Nat) (y : Tape) (j : Int) (lo : gap c+31≤j) :
    source d q c y j=false := by
  have := gap_nonneg c
  rw [source,if_neg (by omega)]
  exact seed.right _ _ _ lo

variable {d : Bool} {q c : Nat} {y : Tape}

theorem source.old (d : Bool) (q c : Nat) (y : Tape) (t : Nat)
    (j : Int) (lo : -1≤j) :
    frame (source d q c y) t j=frame (seed (fun _ => d) c) t j :=
  Ruler.same (a:= -1) (fun _ h => if_neg (by omega)) _ _ lo

theorem source.input (d : Bool) (q c : Nat) (y : Tape) :
    Record c (source d q c y) ∧ source d q c y (-1)=(!d) := by
  refine ⟨(initial (fun _ => d) c).1.copy (fun _ h => if_neg (by omega)),?_⟩
  rw [source,if_neg (by decide)]
  exact (initial _ _).command

theorem source.columns (lo : 9*q+3≤c) (t : Nat) (le : t≤start q)
    (n : Nat) :
    frame (source d q c y) t (-2-n)=signals d q y (n+2) t := by
  induction t generalizing n with
  | zero =>
    rw [origin,source,if_pos (by omega),show (-(-2-(n:Int))).toNat=n+2 by omega]
  | succ t ih =>
    have prev (m : Nat) :
        frame (source d q c y) t (-↑m)=signals d q y m t := by
      match m with
      | 0 =>
        rw [Int.natCast_zero,Int.neg_zero,source.old _ _ _ _ _ _ (by decide),
          (initial _ _).common q lo _ (by unfold start delay at le;omega) _ (by decide)
          (by decide),signals]
        simp
      | 1 =>
        rw [Int.natCast_one,source.old _ _ _ _ _ _ (by decide),
          (initial _ _).common q lo _ (by unfold start delay at le;omega) _ (by decide)
          (by decide),signals]
        simp
      | m+2 =>
        rw [show -↑(m+2:Nat)=(-2:Int)-m by omega]
        exact ih (by omega) m
    rw [add,tick,ih (by omega),show (-2:Int)-n+1= -↑(n+1:Nat) by omega,
      show (-2:Int)-n+2= -↑n by omega,prev,prev]
    conv => rhs;rw [signals,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [signals]

theorem source.prepared (lo : 9*q+3≤c) :
    Motion.Left (run (source d q c y) (start q)) (↑(start q)-2) y := by
  intro n
  have h := source.columns (d:=d) (y:=y) lo (start q) (Nat.le_refl _) n
  rw [frame,signals,Dispatch.makeColumn.end_at,show (-2:Int)-n+↑(start q)=↑(start q)-2-n by omega] at h
  exact h

theorem source.gate (lo : 9*q+3≤c) :
    let x := source d q c y
    let t := delay q
    run x t (↑t-1)=d ∧ run x t t=false ∧ run x t (↑t+1)=high q c ∧
    run x (t+1) t=answer d q c := by
  have ⟨a,b,r,e⟩ := (initial (fun _ => d) c).probe q lo
  have u := source.old d q c y (delay q) (-1) (by decide)
  have v := source.old d q c y (delay q) 0 (by decide)
  have w := source.old d q c y (delay q) 1 (by decide)
  have g := source.old d q c y (start q) (-1) (by decide)
  let T := delay q
  rw [frame,show (-1:Int)+↑(delay q)=↑(delay q)-1 by omega] at u
  rw [frame,Int.zero_add] at v
  rw [frame,Int.add_comm] at w
  rw [frame,show (-1:Int)+↑(start q)=↑(delay q) by unfold start;omega] at g
  exact ⟨u.trans a,v.trans b,w.trans r,g.trans e⟩

end Rule30.Rotor.Front.Pair.Compass.Port
