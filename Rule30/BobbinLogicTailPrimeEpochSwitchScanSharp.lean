import Rule30.BobbinLogicTailPrimeEpochSwitchScanSpacing

/-! A sharp five-ray spacing for moving clock taps. Six added rays
can require two period doublings even after any finite transient. -/

namespace Rule30.WriteChain.Scan.West

open Carrier (ray)
open Clock (Returns Tap)

set_option maxHeartbeats 5000000

theorem separated {x : Row} {p q k l : Nat} (a : Tap x p k) (b : Tap x q l)
    (hp : 0<p) (d : p+p ∣ q) : k+5≤l := by
  obtain ⟨n,rfl⟩ := d
  have e := b.outside ((five a.prior hp).times n)
  omega

/-- Sites 0 through 8 read 110010001 in increasing order. -/
def exampleRow : Row := fun j => decide (j=0 ∨ j=1 ∨ j=4 ∨ j=8)

theorem base : Returns exampleRow 2 0 1 := by
  have r : Clock.Root exampleRow := by
    refine ⟨fun j hj => ?_,rfl⟩
    rw [exampleRow,decide_eq_false (by omega)]
  have h : Returns exampleRow 0 0 1 := r.initial 1
  have a := h.extend (by decide +kernel)
  exact a.extend (by decide +kernel)

theorem full : Returns exampleRow 7 0 2 := by
  have a := (base.times 2).extend (by decide +kernel)
  have b := a.extend (by decide +kernel)
  have c := b.extend (by decide +kernel)
  have d := c.extend (by decide +kernel)
  exact d.extend (by decide +kernel)

theorem six (s : Nat) : ¬ Returns exampleRow 8 s 2 := by
  intro e
  rcases alternatives full (by decide) with a | a
  · have u := a _ (Int.le_refl _)
    exact (show ray exampleRow (0+2+2) (7+1)≠ray exampleRow (0+2) (7+1)
      by decide +kernel) u
  have u := a.flip s (by omega)
  rw [e _ (by decide)] at u
  simp at u

end Rule30.WriteChain.Scan.West
