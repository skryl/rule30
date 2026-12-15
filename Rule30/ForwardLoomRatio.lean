import Rule30.ForwardLoomStrikeApproach

/-! A promised family with two candidates of each size. The
same raw tokens occur on both sides. One shifts a delimiter by
an unbounded distance. The two cases admit no regular separator. -/
namespace Rule30.SparseTag.Ratio
open Depth (group arm line Walk)
open Strike (U D)

def raw (n : Nat) (b : Bool) :=
  if b then Depth.raw (3*(n+1)) (n+1) false else Depth.raw (2*(n+1)) (2*(n+1)) false
def size (n : Nat) := 14*(4*(n+1)+2)
def scale (N : Nat) := (N/28-1)/2-1

theorem length (n : Nat) (b : Bool) : (raw n b).length=size n := by
  cases b <;> simp only [raw,if_true,Bool.false_eq_true,if_false,Depth.length,Depth.size,size] <;>
    omega

theorem recovery (n : Nat) : scale (size n)=n := by unfold scale size;omega

theorem source (n : Nat) (b : Bool) :
    Reaches (CTS.initial program (raw n b)) ↔ b=true := by
  cases b <;> simp [raw,Depth.source] <;> omega

def stage (m n : Nat) := atPhase 0 (stream (line m n false))

theorem high (n : Nat) : Pass 7 (group (2*n)) 7 (group n) False := by
  induction n with
  | zero => exact idle _
  | succ n ih =>
    rw [Nat.mul_succ,Depth.add,show group 2=group 1++group 1 from Depth.add 1 1,Depth.add n 1]
    exact app ih (app Depth.second Depth.first)

theorem halves (m n : Nat) :
    Walk (stage (2*m) (2*n)) (7*(2*(m+n)+2)) (stage m n) := by
  have a : Pass 0 (arm (2*m) false) 7 (arm m false) False :=
    app (Depth.twice m) ((check 0 [D]).iff (by decide +kernel))
  have b : Pass 7 (arm (2*n) true) 0 (arm n true) False := app (high n) copy
  have h := Walk.pass (app a b)
  rw [lineSize,List.length_append,arm,arm,List.length_append,List.length_append,
    Depth.count,Depth.count,List.length_cons,List.length_cons] at h
  rw [show 7*(2*(m+n)+2)=7*(2*m+([D]).length+(2*n+[none].length)) by simp;omega]
  exact h

theorem oddHalves (m n : Nat) :
    Walk (stage (2*m+1) (2*n+1)) (7*(2*(m+n)+4)) (stage m n) := by
  have h := Walk.pass (app (Depth.shrink m false) (Depth.shrink n true))
  rw [lineSize,List.length_append,arm,arm,List.length_append,List.length_append,
    Depth.count,Depth.count,List.length_cons,List.length_cons] at h
  rw [show 7*(2*(m+n)+4)=7*(2*m+1+1+(2*n+1+1)) by omega]
  exact h

theorem mixed (m n : Nat) (h : m%2≠n%2) :
    Pass 0 (arm m false++group n) 0 (arm (m/2) false++group ((n+1)/2)) False := by
  by_cases e : m%2=1
  · have a := app (Depth.shrink (m/2) false) (Depth.twice ((n+1)/2))
    rw [show 2*(m/2)+1=m by omega,show 2*((n+1)/2)=n by omega] at a
    exact a
  have p : Pass 0 (arm m false) 7 (arm (m/2) false) False := by
    have f := Depth.twice (m/2)
    rw [show 2*(m/2)=m by omega] at f
    exact app f ((check 0 [D]).iff (by decide +kernel))
  have b := app (high (n/2)) Depth.second
  rw [←Depth.add,←Depth.add,show 2*(n/2)+1=n by omega,show n/2+1=(n+1)/2 by omega] at b
  exact app p b

end Rule30.SparseTag.Ratio
