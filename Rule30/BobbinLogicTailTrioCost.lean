import Rule30.BobbinLogicTailTrioSchedule

/-! Cubic literal initialization for a finite schedule from any
bounded instruction family. Counts refer to unshared occurrences.
The input operand and the final continuation enter additively. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem mergeSize (f g : Pair) (k n : Nat) (h : n≤2^k) :
    (merge n f g).width ≤ f.width + 5*g.width + 8*(8^k*allowance) := by
  have a := laterSize k n h g.west
  have b := laterSize k n h g.east
  rw [Nat.mul_assoc 4] at a b
  simp only [Pair.width,merge,List.length_append]
  omega

theorem level (p : Program) (B : Nat) (h : ∀t,(one (p t)).width ≤ B)
    (k t n : Nat) (l : n≤2^k) :
    (program p t n).width ≤ 8^k*(B+4*allowance) := by
  induction k generalizing t n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
    · rw [program]; exact Nat.zero_le _
    · rw [program];exact Nat.le_trans (h t) (Nat.le_add_right _ _)
  | succ k ih =>
    rw [Nat.pow_succ] at l
    match n with
    | 0 => rw [program]; exact Nat.zero_le _
    | 1 =>
      rw [program]
      exact Nat.le_trans (h t) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
    | m+2 =>
      let j := (m+2)/2
      have a := ih t j (by omega)
      have b := ih (t+j) (m+2-j) (by omega)
      rw [program]
      refine Nat.le_trans (mergeSize _ _ k j (by omega)) ?_
      have e : 8^k*(B+4*allowance)=8^k*B+4*(8^k*allowance) := by
        rw [Nat.mul_add,Nat.mul_comm (8^k) (4*allowance),
          Nat.mul_assoc 4, Nat.mul_comm allowance]
      rw [Nat.pow_succ,Nat.mul_comm _ 8,Nat.mul_assoc,e]
      rw [e] at a b
      dsimp only [j] at a b
      omega

theorem loadSize (f : Pair) (u : Tape) : (f.load u).length = f.width+u.length := by
  simp only [Pair.load,Pair.width,List.length_append]
  omega

theorem levelLoad (p : Program) (B : Nat) (h : ∀t,(one (p t)).width ≤ B)
    (k t n : Nat) (l : n≤2^k) (v : Tape) :
    ((program p t n).load (later n v)).length ≤ 8^k*(B+8*allowance)+5*v.length := by
  have a := level p B h k t n l
  have b := laterSize k n l v
  rw [Nat.mul_assoc 4] at b
  rw [Nat.mul_add,Nat.mul_comm (8^k) (4*allowance),
    Nat.mul_assoc 4,Nat.mul_comm allowance] at a
  rw [loadSize,Nat.mul_add,Nat.mul_comm (8^k) (8*allowance),
    Nat.mul_assoc 8,Nat.mul_comm allowance]
  omega

theorem literalSize (x : Nat) (u : Tape) :
    (Trio.tape u x).length = 35*x + 5*u.length := by
  have r : (rep unit x).length=7*x := by
    induction x with
    | zero => rfl
    | succ x ih => rw [rep,List.length_append,ih,show unit.length=7 from rfl]; omega
  rw [Trio.tape,Energy.size,board]
  simp only [List.length_append,r]
  change 5*(7*x+u.length)+0=_
  omega

theorem cubic (p : Program) (B : Nat) (h : ∀t,(one (p t)).width ≤ B)
    (t n x : Nat) (v : Tape) :
    (Trio.tape ((program p t n).load (later n v)) x).length ≤
      35*x + 40*(n+1)^3*(B+8*allowance)+25*v.length := by
  let k := (n+1).log2
  have i : n+1<2^(k+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have j : 2^k≤n+1 := Nat.log2_self_le (by omega)
  have a := levelLoad p B h (k+1) t n (by omega) v
  have e : 8^(k+1) ≤ 8*(n+1)^3 := by
    rw [Nat.pow_succ,Nat.mul_comm _ 8,show 8^k=(2^k)^3 by
      rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j _)
  have b := Nat.mul_le_mul_right (B+8*allowance) e
  rw [literalSize,Nat.mul_assoc 40]
  rw [Nat.mul_assoc 8] at b
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
