import Rule30.CouplerStripeSelectBankVoteBounceSpace

/-! Left permutivity lets a finite initial patch prescribe
the entire output on its corresponding right-moving interval.
This only changes the initial configuration. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem place (x target : Row) (s : Nat) (i : Int) (n : Nat) :
    ∃y,Flow.Patch y x i n ∧ ∀u : Int,Flow.site i n<u → u≤i → right y s u=target u := by
  induction n with
  | zero =>
    refine ⟨x,fun _ _ => rfl,?_⟩
    intro u l e
    unfold Flow.site at l
    omega
  | succ n ih =>
    obtain ⟨z,h,g⟩ := ih
    obtain ⟨y,f,v⟩ := Flow.setOne z (Flow.site i n) s (target (Flow.site i n))
    refine ⟨y,?_,?_⟩
    · intro u l
      rw [f u (by unfold Flow.site at *;omega)]
      exact h u (by unfold Flow.site at *;omega)
    intro u l e
    by_cases p : u=Flow.site i n
    · rw [p,v]
    have b : Shared (Flow.site i n+1) y z := fun _ w => f _ (by omega)
    exact (b.after s _ (by unfold Flow.site at *;omega)).trans
      (g u (by unfold Flow.site at *;omega) e)

theorem enabled {x : Row} {n : Nat} (g : Flow.Patch x (Depth.base true) (-15) n) :
    Pivot.Enabled x := by
  have f : Shared (-14) x (Depth.base true) := Flow.outside g
  have z (i : Int) (u : -14≤i) (w : i<0) := (f i u).trans (Depth.origin _ _ w)
  exact ⟨⟨fun i u => f _ (by omega),z _ (by decide) (by decide),z _ (by decide) (by decide)⟩,
    z _ (by decide) (by decide),Flow.patchEdge (by decide) g⟩

theorem filled (m n : Nat) :
    ∃x,Flow.Patch x (Depth.base true) (-15) n ∧ Pivot.Enabled x ∧
      ∀u : Int,-14-↑n≤u → u<0 → right x (Rise.pulse m) u=false := by
  obtain ⟨x,h,g⟩ := place (Depth.base true) (fun _ => false) (Rise.pulse m) (-15) n
  have e := enabled h
  refine ⟨x,h,e,?_⟩
  intro u l r
  by_cases w : -14≤u
  · rw [←Rise.tagged]
    exact Pivot.odd e.state e.adj _ _ w r
  exact g _ (by unfold Flow.site;omega) (by omega)

end Rule30.WriteChain.Select.Bank.Vote.Bounce
