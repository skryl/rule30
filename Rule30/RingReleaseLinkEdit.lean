import Rule30.RingReleaseLinkPhysical

/-! Flip any chosen subset of the actual stored operands. Do not
touch the program, neighboring rays or other cells anywhere on the
infinite row. Every gate uses the substituted operand, carrying its
result all the way into the next gate. -/
namespace Rule30.RingRelease.Link
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1100000

def trial (x : Tape) (n : Nat) (e : Tape) : Row := fun i =>
  row (toggle n e (atTime x (early n))) (i-↑(early n))
def after (x : Tape) (n : Nat) (e : Tape) (i : Nat) :=
  run (trial x n e) (late n-early n) (site (late n) i)

variable {j n : Nat} {x : Tape} {f : Code}

theorem marked (e : Tape) (i : Nat) :
    mask n e i=true ↔ ∃ j<n,e j=true ∧ i=operand j := by
  constructor
  · unfold mask
    split
    · intro h;exact ⟨_,by omega,h,by unfold operand start;omega⟩
    simp
  rintro ⟨j,l,t,rfl⟩
  rw [operand,atRay l _ (by decide),if_pos rfl,t]

theorem only (x e : Tape) (n : Nat) (i : Int) :
    trial x n e i≠run (row x) (early n) i ↔
      ∃ j<n,e j=true ∧ i=site (early n) (operand j) := by
  have r := saved x (early n) (i-↑(early n))
  rw [Int.sub_add_cancel] at r
  rw [trial,←r,row,row]
  by_cases h : i-↑(early n)>0
  · rw [if_pos h,if_pos h]
    exact iff_of_false (by simp) (by rintro ⟨j,_,_,l⟩;unfold site at l;omega)
  rw [if_neg h,if_neg h,toggle]
  have a (u v : Bool) : (u ^^ v)≠u ↔ v=true := by cases u <;> cases v <;> decide
  rw [a,marked]
  apply exists_congr
  intro j;apply and_congr_right';apply and_congr_right'
  unfold site;omega

theorem shift (x e : Tape) (n t : Nat) (i : Int) :
    run (trial x n e) t i=run (row (toggle n e (atTime x (early n)))) t (i-↑(early n)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih];congr 2 <;> omega

theorem replay (x e : Tape) {i : Nat} (h : i<start n) :
    after x n e i=scan (toggle n e (scan x)) i := by
  have p : 0<n := by unfold start at h;omega
  have l := ordered p
  have a := (wait (toggle n e (atTime x (early n))) (start n) (start n+1)
    1 i (by omega) (by omega) h).2
  have b : after x n e i=scan (toggle n e (atTime x (early n))) i := by
    refine Eq.trans ?_ a
    change after x n e i=atTime _ (late n-early n) i
    rw [after,shift,atTime,Cascade.frame,site];congr 1;omega
  rw [b]
  apply same_prefix (n:=start n) _ _ h
  intro k u
  rw [toggle,toggle,early,observe _ _ _ _ (by omega) u];rfl

theorem arbitrary (r : Installed x f n) (e : Tape) (h : j<n) :
    after x n e (operand j)=(data f e j ^^ fold f e j) ∧
    after x n e (port j)=fold f e (j+1) := by
  rw [replay _ _ (by unfold operand start;omega),replay _ _ (by unfold port start;omega)]
  exact (chain r e h).2

end Rule30.RingRelease.Link
