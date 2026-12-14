import Rule30.RingScan

/-!
At predetermined, increasing dates one forward orbit implements
arbitrarily many inverse scans on expanding prefixes. The one-step
law also holds when a cell changes at a read.
-/
namespace Rule30.RingScan
open Cascade

def row (x : Tape) : Row := fun i => if i>0 then false else x (-i).toNat

def atTime (x : Tape) (t : Nat) : Tape := fun i => frame (row x) 0 t i

theorem blank (x : Tape) (i : Int) (h : i>0) : row x i=false := by
  rw [row,if_pos h]

theorem run_eq (x : Tape) (t : Nat) : atTime x t=steps x t := by
  induction t with
  | zero =>
    funext i
    simp [atTime,frame,row,run,steps]
  | succ t ih =>
    rw [steps,← ih]
    funext i
    rw [atTime,update]
    match i with
    | 0 =>
      simp [push,atTime,ahead _ _ (blank x) t (-1) (by decide),ahead _ _ (blank x) t (-2) (by decide)]
    | 1 =>
      simp [push,atTime,ahead _ _ (blank x) t (-1) (by decide)]
    | i+2 =>
      rw [push,show ↑(i+2:Nat)-(1:Int)=↑(i+1:Nat) by omega,
        show ↑(i+2:Nat)-(2:Int)=↑i by omega]
      rfl

theorem cyclic (x : Tape) (t d i : Nat) (hi : i<d) :
    steps x (t+2^d) i=steps x t i := by
  rw [← run_eq,← run_eq]
  exact prefix_period _ _ (blank x) d t i (by omega)

def date (d n : Nat) := 2^d-n

theorem observe (x : Tape) (d n i : Nat) (hn : n≤d) (hi : i<d) :
    atTime x (date d n) i=passes x n i := by
  have h := Nat.lt_two_pow_self (n:=d)
  rw [run_eq,← cancel x n,← steps_add,show n+date d n=0+2^d by unfold date;omega,
      cyclic _ _ _ _ hi,cancel]
  rfl

theorem wait (x : Tape) (d e n i : Nat) (hn : n≤d) (le : d<e) (hi : i<d) :
    date d n<date e (n+1) ∧
    atTime x (date e (n+1)-date d n) i=scan x i := by
  have a := Nat.lt_two_pow_self (n:=d)
  have b : 2^d*2≤2^e := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) le
  have c := Nat.lt_two_pow_self (n:=e)
  have hd : 2^d+1<2^e := by
    by_cases h : d=0
    · omega
    omega
  refine ⟨by unfold date;omega,?_⟩
  rw [run_eq,← invert x]
  let t := date e (n+1)-date d n
  have z : steps (scan x) (1+t+2^d) i=scan x i := by
    rw [show 1+t+2^d=0+2^e by unfold t date;omega,cyclic _ _ _ _ (by omega)]
    rfl
  rw [cyclic _ _ _ _ hi,steps_add] at z
  rw [invert x]
  change steps (push (scan x)) t i=scan x i at z
  rw [invert] at z
  exact z

end Rule30.RingScan
