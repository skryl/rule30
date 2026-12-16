import Rule30.PentaMirrorContact

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}
open Toll (plate sparse)
open Toll.Station (machine cable lifted uniform initialMask)
open Rule30.HiddenTile.Holly.Home (period)
variable (p : Two.CM.Table) (σ : Two.CM.State)
open Toll.Station (Driven Driver)
variable {Q : Type} {u : Driver Q} {m : Nat → Row}

theorem active : Driven (machine p σ) (showRow p σ) :=
  Toll.Station.driven p σ _ (row p σ) (rule p σ)

/-- Even this three-column trace cannot be copied literally by one
unmodified Rule 30 orbit, regardless of its initial row. -/
theorem outside :
    ∃t,∀x : Row,
      (x (-2)≠showRow p σ t (-2) ∨ x (-1)≠showRow p σ t (-1)) ∨
      (step x (-1)≠showRow p σ (t+1) (-1) ∨ step x 0≠showRow p σ (t+1) 0) := by
  obtain ⟨t,h⟩ := extraExists (machine p σ) (showRow p σ)
  refine ⟨t,fun x => ?_⟩
  by_cases b : step x (-1)=showRow p σ (t+1) (-1)
  · by_cases c : step x 0=showRow p σ (t+1) 0
    · exact Or.inl (opening (active p σ) h x b c)
    exact Or.inr (Or.inr c)
  exact Or.inr (Or.inl b)

theorem discrepancy (x : Row) :
    ∃t i, -2≤i ∧ i≤0 ∧ run x t i≠showRow p σ t i := by
  obtain ⟨t,h⟩ := outside p σ
  rcases h (run x t) with (b|b)|(b|b)
  · exact ⟨t,-2,by decide,by decide,b⟩
  · exact ⟨t,-1,by decide,by decide,b⟩
  · exact ⟨t+1,-1,by decide,by decide,b⟩
  exact ⟨t+1,0,by decide,by decide,b⟩


end Rule30.Penta.Mirror
