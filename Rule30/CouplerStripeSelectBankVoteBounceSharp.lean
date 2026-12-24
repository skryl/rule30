import Rule30.CouplerStripeSelectBankVoteBounceFill

/-! Two flags really can be required on a finite patch.
One flag can even survive across any prescribed finite number of
later launches, while those launches use the second flag. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem long (m u : Nat) :
    ∃x,Flow.Patch x (Depth.base true) (-15) (2*u) ∧ Pivot.Enabled x ∧
      Track.Live x (Rise.pulse m) u := by
  obtain ⟨x,h,e,f⟩ := filled m (2*u)
  obtain ⟨k,a,_,g⟩ := Rise.atPulse e m
  refine ⟨x,h,e,(Track.alive e (Track.atTime e m) g.scan).mpr ?_⟩
  by_cases l : u≤k
  · exact l
  have := Depth.nearSpot k a
  have p := g.scan.address.mark
  have y := g.scan.address.size
  rw [f _ (by omega) (by omega)] at p
  contradiction

theorem sharp (m j : Nat) :
    ∃x,Flow.Patch x (Depth.base true) (-15) (2*Rise.pulse j) ∧ Pivot.Enabled x ∧
      ∀n : Nat,m<n → n≤j →
        Flag x (Rise.pulse n) (2*↑(Rise.pulse m)-↑(Rise.pulse n)) ∧
        Flag x (Rise.pulse n) (Rise.pulse n) ∧
        2*↑(Rise.pulse m)-↑(Rise.pulse n)<(↑(Rise.pulse n) : Int) := by
  obtain ⟨x,h,e,c,f⟩ := long m (Rise.pulse j)
  refine ⟨x,h,e,?_⟩
  intro n a b
  have w := increasing (show m+1≤n from a)
  rw [Rise.twice] at w
  have := increasing b
  have := Track.positive m
  refine ⟨⟨Rise.pulse m,Rise.pulse n-Rise.pulse m,by omega,by omega,
    (exactLaunch e _).mpr ⟨_,rfl⟩,c,?_⟩,launch ((exactLaunch e _).mpr ⟨_,rfl⟩),by omega⟩
  exact fun _ u => f _ (by omega)

end Rule30.WriteChain.Select.Bank.Vote.Bounce
