import Rule30.RingReleaseSweepSlots
import Rule30.RingReleaseSweepPins

/-! The forward orbit displays each generated AND repeatedly on its
original ray and exposes a nonlinear composition at every active port.
The dates and positions use the layout alone. -/
namespace Rule30.RingRelease.Sweep
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1200000

def line (f : Program) (n : Nat) := row (board f dark n)
def budget (n k : Nat) := size n+2*k+2
def arrival (n k : Nat) := date (budget n k) (depth k)
def output (n k : Nat) := date (budget n k+1) (depth k+1)
def input (x : Row) (n k j : Nat) := Link.view x (arrival n k) (pin n j)
def out (x : Row) (n k j : Nat) := Link.view x (output n k) (target n j)

variable {j k l n : Nat}

theorem bounds (h : k<n) : depth k+1<size n :=
  Nat.lt_of_lt_of_le (fits k) (longer h)

theorem opens (h : k<n) : arrival n k<output n k :=
  (wait dark (budget n k) (budget n k+1) (depth k) 0
    (by have := bounds h;unfold budget;omega) (by omega) (by unfold budget;omega)).1

theorem next (h : k+1<n) : output n k<arrival n (k+1) := by
  have a : budget n (k+1)=budget n k+1+1 := by unfold budget;omega
  have b : budget n k+1<2^(budget n k+1) := Nat.lt_two_pow_self
  have := bounds h
  have d : size n<budget n k := by unfold budget;omega
  rw [output,arrival,a,date,date,Nat.pow_succ 2 (budget n k+1)]
  omega

theorem precedes (a : k≤l) (b : l<n) : arrival n k<output n l := by
  induction l with
  | zero => rw [show k=0 by omega];exact opens b
  | succ l ih =>
    by_cases h : k=l+1
    · rw [h];exact opens b
    exact Nat.lt_trans (ih (by omega) (by omega)) (Nat.lt_trans (next b) (opens b))

variable (f : Program)

theorem patch (n : Nat) (i : Int) (h : i>0 ∨ i≤-↑(size n)) : line f n i=false := by
  rw [line,row];split
  · rfl
  exact finite _ _ _ _ (by omega)

theorem generated (a : j≤k) (b : k<n) :
    input (line f n) n k j=((f j).x && (f j).y) := by
  have v := inside (show j<n by omega)
  have h := bounds b
  rw [input,arrival,line,Link.forward _ _ _ _ (by unfold budget;omega)
    (by unfold budget;omega),value f dark a b,data,show dark j=false by rfl,Bool.xor_false]
  rfl

theorem result (e : Tape) (a : j≤k) (b : k<n) :
    out (row (board f e n)) n k j=answer f e j k := by
  have v := inside (show j<n by omega)
  have h := bounds b
  rw [out,output,Link.forward _ _ _ _ (by unfold budget;omega) (by unfold budget;omega),
    read _ _ a b]

theorem update (a : j≤k) (b : k<n) :
    let x := line f n
    let v := if j=k then false else out x n k (j+1)
    out x n k j=(f j).gate.eval v (input x n k j) := by
  dsimp only
  rw [generated f a b,line,result f dark a b,answer,step f dark a,applyGate,data,
    show dark j=false by rfl,Bool.xor_false]
  by_cases h : j=k
  · rw [h,if_pos rfl,idle];rfl
  rw [if_neg h,result f dark (by omega) b];rfl

end Rule30.RingRelease.Sweep
