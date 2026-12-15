import Rule30.QuickStopFreeEdit

/-! The same site-22 inversion also works in reverse. At the
123rd boundary of the finite seed, it prevents the one break
and places the row in the neutral set seven cycles later. -/
namespace Rule30.Quick.Stop.Free.Port

variable {x : Row} {k t : Nat}

theorem Primed.running (a : Primed x) (e : ∀ j<k,issued x j=false)
    (u : t<11*k) : run x t 3=idle t := by
  apply a.armed.through (k:=k) _ (by omega)
  intro i l
  exact (a.visit (k:=i) (fun j r => e j (by omega))).wait

def vetoSeed := raw lateSeed 123 ^^^ 2^21

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem veto_ready :
    Primed (changed late 123) ∧ Upper (changed late 123) (35+11*7) vetoSeed := by
  have h := late_ready.path (w:=35+11*7) (east _ _) (by decide) history.1
  exact ⟨h.1.invert,h.2.1.invert⟩

theorem veto_history :
    clear vetoSeed 7=true ∧ raw vetoSeed 7%2^35=(state false).get 18 := by
  decide +kernel

theorem Primed.neutral {z : Nat} (g : Primed x) (v : Upper x 35 z)
    {i : Fin (state false).size} (f : z%2^35=(state false).get i.val) : Neutral x := by
  refine ⟨fun j => (g.1 j).trans (align 0 j).symm,i,?_⟩
  exact (v.equal (d:=35) (by decide) (by decide)).trans f

theorem veto_renewed : Neutral (run (changed late 123) 77) := by
  obtain ⟨g,v,_⟩ := veto_ready.1.path veto_ready.2 (by decide) veto_history.1
  exact g.neutral (i:=⟨18,by decide⟩) v veto_history.2

theorem veto_future (t : Nat) : run (changed late 123) t 3=idle t := by
  by_cases u : t<77
  · exact veto_ready.1.running
      (veto_ready.1.path veto_ready.2 (by decide) veto_history.1).2.2 u
  have h := veto_renewed.running.1 (t-77)
  rw [←run_add,show 77+(t-77)=t by omega,idle,show (t-77)%11=t%11 by omega] at h
  exact h

theorem veto (t : Nat) : edit late 123 t 3=idle t := by
  rw [edit]
  split
  · exact late_break.1 t (by omega)
  rw [veto_future,idle,idle,show (t-11*123)%11=t%11 by omega]

end Rule30.Quick.Stop.Free.Port
