import Rule30.RingReleaseSweepCompare
import Rule30.RingReleaseEdit

/-! One intervention after an arbitrary number of arrivals. Change an
arbitrary subset of the generated operands and nothing else. All later
arrivals reuse exactly those new bits, including at the nonlinear gates.
Nothing is written into the ordinary run. -/
namespace Rule30.RingRelease.Sweep
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1300000

def hits (n k : Nat) (e : Tape) (i : Int) :=
  (List.range (k+1)).any fun j => e j && decide (i=Link.site (arrival n k) (pin n j))
def trial (f : Program) (n k : Nat) (e : Tape) : Row := fun i =>
  run (line f n) (arrival n k) i ^^ hits n k e i
def after (f : Program) (n k l j : Nat) (e : Tape) :=
  run (trial f n k e) (output n l-arrival n k) (Link.site (output n l) (target n j))

variable (f : Program) (e : Tape) {j k l n : Nat}

theorem only (n k : Nat) (i : Int) :
    trial f n k e i≠run (line f n) (arrival n k) i ↔
      ∃r≤k,e r=true ∧ i=Link.site (arrival n k) (pin n r) := by
  have q (v x : Bool) : (v ^^ x)≠v ↔ x=true := by cases v <;> cases x <;> decide
  simp [trial,q,hits,List.any_eq_true,Nat.lt_succ_iff]

theorem compare (l : k<n) (i : Int) (h : ↑(arrival n k)-↑(size n)<i) :
    trial f n k e i=run (row (board f (select k e) n)) (arrival n k) i := by
  have g := (only f e n k i).trans (contact f e l i h).symm
  revert g
  generalize trial f n k e i=a
  generalize run (line f n) (arrival n k) i=b
  generalize run (row (board f (select k e) n)) (arrival n k) i=c
  cases a <;> cases b <;> cases c <;> decide

theorem future (a : k≤l) (b : l<n) (p : j≤l) :
    after f n k l j e=answer f (select k e) j l := by
  have v := inside (show j<n by omega)
  have t := precedes a b
  rw [after,cone (compare f e (show k<n by omega)) _ _ (by unfold Link.site;omega),
    ←run_add,Nat.add_sub_of_le (Nat.le_of_lt t)]
  exact result f (select k e) p b

theorem reuse (a : k≤l) (b : l<n) (p : j≤l) :
    let v := if j=l then false else after f n k l (j+1) e
    let m := input (line f n) n l j ^^ select k e j
    after f n k l j e=(f j).gate.eval v m := by
  dsimp only
  rw [future f e a b p,answer,step f _ p,applyGate,data,generated f p b]
  by_cases h : j=l
  · rw [h,if_pos rfl,idle];rfl
  rw [if_neg h,future f e a b (by omega)];rfl

end Rule30.RingRelease.Sweep
