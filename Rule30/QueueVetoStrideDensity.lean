import Rule30.QueueVetoStrideRun

/-! Over the next 2^j ranks from rank j, the average gap can
undershoot two by at most a single cell in total. A gap of at least
three fully compensates an earlier unit gap. A second uncompensated
unit gap is too far away by the exact run law. -/
namespace Rule30.QueueVeto.Stride
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)

variable (c : Clock)

private theorem bound (j m : Nat) (u : m≤2^j) :
    c.tap (j+m)+2*↑m≤c.tap j+1 ∧
    (c.tap (j+m)+2*↑m=c.tap j+1 → ∃r k, j≤r ∧ j+m=r+1+k ∧ Run c r k) := by
  induction m with
  | zero =>
    rw [Nat.add_zero,Int.natCast_zero]
    constructor
    · omega
    intro v;omega
  | succ m ih =>
    obtain ⟨a,d⟩ := ih (by omega)
    have f := c.decrease (j+m)
    rw [←Nat.add_assoc]
    by_cases g : c.tap (j+m+1)=c.tap (j+m)-1
    · have t : c.tap (j+m)+2*↑m<c.tap j+1 := by
        by_cases e : c.tap (j+m)+2*↑m=c.tap j+1
        · obtain ⟨r,k,p,b,q⟩ := d e
          rw [b] at g
          have z := separation c q g
          have y : 2^j≤2^r := Nat.pow_le_pow_right (by decide) p
          omega
        omega
      refine ⟨by omega,fun _ => ⟨j+m,0,by omega,by omega,g,?_⟩⟩
      intro i l;omega
    refine ⟨by omega,fun v => ?_⟩
    obtain ⟨r,k,p,b,q⟩ := d (by omega)
    refine ⟨r,k+1,p,by omega,q.1,?_⟩
    intro i l
    by_cases e : i=k
    · rw [e,←b];omega
    exact q.2 _ (by omega)

theorem density (j m : Nat) (u : m≤2^j) : c.tap (j+m)+2*↑m≤c.tap j+1 :=
  (bound c j m u).1

/-- Endpoints of successive intervals 0, 1, 3, 11, 2059, ... -/
def limit : Nat → Nat
  | 0 => 0
  | m+1 => limit m+2^limit m

theorem distance (k m : Nat) (e : k≤limit m) : c.tap k+2*↑k≤c.d-1+↑m := by
  induction m generalizing k with
  | zero =>
    have h : c.tap 0<c.d := by
      apply Int.lt_of_not_ge
      intro p
      exact (c.change 0).1 (c.fixed _ _ p)
    rw [limit] at e
    rw [show k=0 by omega]
    omega
  | succ m ih =>
    by_cases b : k≤limit m
    · have := ih k b;omega
    rw [limit] at e
    have g := density c (limit m) (k-limit m) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at g
    have := ih (limit m) (Nat.le_refl _)
    omega

theorem grows (m : Nat) : 2059*2^m≤limit (m+4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ,show m+1+4=m+4+1 by omega,limit]
    have b : limit (m+4)<2^limit (m+4) := Nat.lt_two_pow_self
    omega

theorem width (n : Nat) : 16*n+17≤limit (n.log2+4) := by
  have b := grows n.log2
  have p : 0<2^n.log2 := Nat.two_pow_pos _
  have q : n<2^(n.log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at q
  omega

end Rule30.QueueVeto.Stride
