import Rule30.RingReleaseLinkFlow

/-! Two ordinary forward dates independent of both code and inputs.
The first exposes all nonlinear operands. The next exposes each
binary operation and an additional XOR at the original operand ray.
Every finite prefix uses blank exteriors. -/
namespace Rule30.RingRelease.Link
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1000000

def load (f : Code) (n : Nat) := row (put f n)
def early (n : Nat) := date (start n) 1
def late (n : Nat) := date (start n+1) 2
def site (t i : Nat) := (t:Int)-↑i
def view (x : Row) (t i : Nat) := run x t (site t i)

variable {j n : Nat} {x : Tape} {f : Code}

theorem finite (f : Code) (n : Nat) (i : Int) (h : i>0 ∨ i≤-↑(start n)) :
    load f n i=false := by
  rw [load,row]
  split
  · rfl
  rw [put,if_neg (by unfold start at h;omega)]

theorem ordered (h : 0<n) : early n<late n :=
  (wait dark (start n) (start n+1) 1 0 (by unfold start;omega) (by omega)
    (by unfold start;omega)).1

theorem forward (x : Tape) (d k i : Nat) (l : k≤d) (u : i<d) :
    view (row x) (date d k) i=passes x k i := by
  simpa only [atTime,Cascade.frame,Int.zero_add,view,site] using observe x d k i l u

theorem unedited (r : Installed x f n) (h : j<n) :
    view (row x) (early n) (operand j)=product (f j).data ∧
    view (row x) (late n) (operand j)=(product (f j).data ^^ fold f dark j) ∧
    view (row x) (late n) (port j)=fold f dark (j+1) := by
  have a := chain r dark h
  rw [off,data,show dark j=false by rfl,Bool.xor_false] at a
  have i : operand j<start n := by unfold operand start;omega
  have k : port j<start n := by unfold port start;omega
  rw [early,late,forward _ _ _ _ (by omega) i,forward _ _ _ _ (by omega) (by omega),
    forward _ _ _ _ (by omega) (by omega)]
  exact a

theorem update (f : Code) (h : j<n) :
    let x := load f n
    let v := if j=0 then false else view x (late n) (port (j-1))
    view x (late n) (port j)=(f j).op.eval v (view x (early n) (operand j)) := by
  have a := unedited (here f n) h
  dsimp only [load]
  rw [a.1,a.2.2,fold,data,show dark j=false by rfl,Bool.xor_false]
  cases j with
  | zero => rfl
  | succ j =>
    rw [if_neg (by omega), Nat.add_sub_cancel, (unedited (here f n) (by omega : j<n)).2.2]

end Rule30.RingRelease.Link
