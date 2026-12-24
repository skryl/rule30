import Rule30.CouplerStripeQuartetSignalPath
import Rule30.CouplerStripeQuartetSignalEncode
import Rule30.CouplerStripeQuartetSignalCheck0
import Rule30.CouplerStripeQuartetSignalCheck1
import Rule30.CouplerStripeQuartetSignalCheck2
import Rule30.CouplerStripeQuartetSignalCheck3
import Rule30.CouplerStripeQuartetSignalCheck4
import Rule30.CouplerStripeQuartetSignalCheck5
import Rule30.CouplerStripeQuartetSignalCheck6
import Rule30.CouplerStripeQuartetSignalCheck7
import Rule30.CouplerStripeQuartetSignalCheck8

/-! Assemble all checked rank comparisons. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem rows (k : Nat) (u : k<9) : cert.Rows k := by
  have a : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8

theorem ranked : Ranked cert := by
  intro i j b c
  have e := rows (i/19) (by omega) ⟨i%19,by omega⟩ ⟨j,c⟩
  change cert.Constrains (19*(i/19)+i%19) j at e
  rwa [Nat.div_add_mod] at e

end Rule30.WriteChain.Quartet.Signal
