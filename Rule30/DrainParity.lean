import Rule30.DrainRoute

/-!
Zero test for the number of marks. A nonzero count may be even on
several successive passes. A power-of-two timer lets us examine each
binary digit, including the high bit in the equality case.
-/
namespace Rule30.Drain
open Plan (Target)
open Machine (Route)
variable (p : Target) (q : p.Phase)

theorem filters (v : Tape) (k : Nat) (a : active v=2^k) (b : marks v≤active v) :
    (0<marks v ∧ Route (state p q .check v) (machine p).terminal) ∨
    (marks v=0 ∧ ∃ u, bits u=bits v ∧ clocks u=clocks v ∧
      Route (state p q .check v) (state p q .compute u)) := by
  induction k generalizing v
  all_goals
    by_cases h : marks v%2=1
    · exact .inl ⟨by omega,parity_stop p q v h⟩
    let x := (machine p).out (.check,q) 0 v
    let y := (machine p).out (.timer,q) 0 x
    obtain ⟨ex,cx,ax,mx⟩ := check p q v 0
    obtain ⟨ey,cy,my,ay⟩ := timer p q x 0
    have d := parity_continue p q v h
    change bits x=bits v at ex
    change clocks x=clocks v at cx
    change active x=active v at ax
    change marks x=(0%2+marks v)/2 at mx
    change marks y=marks x at my
    change active y=(0%2+active x)/2 at ay
    simp only [Nat.zero_mod,Nat.zero_add] at mx ay
  · rw [Nat.pow_zero] at a
    exact .inr ⟨by omega,y,ey.trans ex,cy.trans cx,
      d.join (timer_one p q x (by omega))⟩
  · rename_i k ih
    rw [Nat.pow_succ] at a
    have r := d.join (timer_even p q x (by omega))
    rcases ih y (by omega) (by omega) with ⟨l,t⟩ | ⟨z,u,e,c,t⟩
    · exact .inl ⟨by omega,r.join t⟩
    · exact .inr ⟨by omega,u,e.trans (ey.trans ex),c.trans (cy.trans cx),r.join t⟩

end Rule30.Drain
