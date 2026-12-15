import Rule30.TransitGaugeWord

/-!
For counts in units of four cells, the comparison drives a NAND
on the input following the east count. The station compares the
two amounts independently of that data and of every later cell.
-/
namespace Rule30.Transit.Gauge

variable {x : Row} {m n : Nat}

private theorem recovered (h : Holds x 0 n) (u : 3≤n) :
    Holds (run x 2) 0 0 := by
  have first : Rail (step x) := by
    intro j hj
    exact h.left_step _ hj
  have high : step x 0=true := by
    rw [h.output,decide_eq_true rfl,decide_eq_false (by omega)]
    rfl
  have low1 : step x 1=false := by
    rw [h.right_step _ (by decide) (by omega),decide_eq_false (by omega)]
  have low2 : step x 2=false := by
    rw [h.right_step _ (by decide) (by omega),decide_eq_false (by omega)]
  constructor
  · intro j hj
    by_cases e : j=0
    · rw [e,run,run,run,step,show (0:Int)-1= -1 by decide,first.active,high,
        localRule,Bool.true_or]
      rfl
    exact first.next j (by omega)
  intro j hj hq
  rw [show j=1 by omega,decide_eq_true (by omega)]
  change localRule (step x 0) (step x 1) (step x 2)=true
  rw [high,low1,low2]
  rfl

theorem Holds.early (h : Holds x m n) (u : m+3≤n) :
    Holds (run x (n+2)) 0 0 := by
  have a := h.before m (by omega) (by omega)
  rw [Nat.sub_self] at a
  have b := (recovered a (by omega)).equal (n-m)
  rw [← run_add,← run_add,show m+(2+(n-m))=n+2 by omega] at b
  simpa using b

theorem Holds.late (h : Holds x m n) (u : n+2≤m) :
    run x (n+2) 0=true ∧ run x (n+2) 1=false := by
  have a := (h.first_order u).1
  have high := (order.temporal.mp a).1
  have z := h.before n (by omega) (by omega)
  have e := z.right_step.neighbor
  rw [decide_eq_true (by omega)] at e
  refine ⟨(order.temporal.mp a).2,?_⟩
  change localRule (run x (n+1) 0) (step (run x n) 1) (run x (n+1) 2)=false
  rw [high,e,localRule,Bool.true_or]
  rfl

/-- Literal complementary bits on the current physical row.
The read time depends on the east count alone. -/
theorem pair (h : Holds x (4*m) (4*n)) :
    run x (4*n+2) 0=decide (n<m) ∧
    run x (4*n+2) 1=decide (m≤n) := by
  by_cases e : n<m
  · rw [decide_eq_true e,decide_eq_false (by omega)]
    exact h.late (by omega)
  have a : Holds (run x (4*n+2)) 0 0 := by
    by_cases q : m=n
    · subst m
      have b := h.equal (4*n+2)
      rw [show 4*n-(4*n+2)=0 by omega] at b
      exact b
    exact h.early (by omega)
  rw [a.left.center,a.right.neighbor,decide_eq_false e,decide_eq_true (by omega : m≤n)]
  decide

/-- The right register of the comparison is overwritten with
NAND of the comparison and its actual neighbor. -/
theorem gate (h : Holds x (4*m) (4*n)) :
    run x (4*n+3) 1=(!(decide (n<m) && run x (4*n+2) 2)) := by
  obtain ⟨a,b⟩ := pair h
  change localRule (run x (4*n+2) 0) (run x (4*n+2) 1) (run x (4*n+2) 2)=_
  rw [a,b]
  by_cases e : n<m
  · simp [localRule,e,show ¬m≤n by omega]
  simp [localRule,e,show m≤n by omega]

theorem nand (h : Holds x (4*m) (4*n)) :
    run x (4*n+3) 1=(!(decide (n<m) && select x (4*n))) := by
  rw [gate h]
  by_cases u : n<m
  · rw [h.transmit (by omega),decide_eq_false (by omega : ¬4*n%2=1),Bool.xor_false]
  simp [u]

theorem order_detects (h : Holds x (4*m) (4*n)) :
    order.eventually x ↔ n<m := by
  rw [h.compare]
  omega

end Rule30.Transit.Gauge
