import Rule30.QuickStopFreeLeadWord

/-! Four consecutive pairs at either first deviation also
occur on an orbit which never breaks. -/
namespace Rule30.Quick.Stop.Free.Port.Lead

def four (x : Row) (t : Nat) :=
  (pair (run x (t-3)) 19,pair (run x (t-2)) 19,pair (run x (t-1)) 19,pair (run x t) 19)

theorem sharp {x : Row} {k : Nat} (a : Primed x) (g : First (issued x) k) :
    four x (date x k)=four (seedRow seed) (if choice x k=2 then 8 else 5) := by
  have y := timing a g
  have e (j : Nat) : pair (run (seedRow seed) j) 19=rhythm j :=
    (quiet seed_neutral.primed seed_neutral.running.2 j).1
  rw [four,four,through a g.2 (by omega),through a g.2 (by omega),through a g.2 (by omega),
    breakAt a g,e,e,e,e]
  rcases y with ⟨u,h,_⟩|⟨_,u,h,_⟩
  · rw [u,if_pos rfl]
    unfold rhythm
    rw [show (date x k-3)%11=2 by omega,show (date x k-2)%11=3 by omega,
      show (date x k-1)%11=4 by omega,show date x k%11=5 by omega]
    decide
  rw [h,u];decide

theorem minimal (d : Nat) (l : 0<d) (u : d<11) :
    ∃ i,i<11 ∧ (rhythm i).2≠(rhythm (i+d)).2 := by
  have h : ∀ j : Fin 11,0<j.val →
      ¬∀ i : Fin 11,(rhythm i.val).2=(rhythm (i.val+j.val)).2 := by decide +kernel
  apply Classical.byContradiction
  intro q
  exact h ⟨d,u⟩ l (fun i => Classical.byContradiction (fun v => q ⟨_,i.isLt,v⟩))

theorem late :
    First (signal Port.late) 1358 ∧ forecast Port.late 1358=1385 := by
  have u := word late_ready late_first
  have h := timing late_ready late_first
  have b : date Port.late 123=1358 := by omega
  rw [b,late_response] at u
  exact u

end Rule30.Quick.Stop.Free.Port.Lead
