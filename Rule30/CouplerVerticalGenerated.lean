import Rule30.CouplerVerticalCopper
import Rule30.QueueVetoGeneratedResult

/-! The identical vertical test also covers the earlier generated
read with appendant lengths 3, 300 and 0. -/
namespace Rule30.Coupler.Vertical
open QueueVeto.Contact
namespace Generated
open QueueVeto.Generated

variable (k : Nat) (b : Bool)

theorem prior : Prior (QueueVeto.Generated.start k b) (date k) := by
  refine ⟨↑(QueueVeto.Generated.entry k),0,by decide,by decide,?_,?_⟩
  · intro t a
    have f : ∀ t : Nat, ∀ i>roof k+↑t, run (QueueVeto.Generated.start k b) t i=false := by
      intro u
      induction u with
      | zero => simpa [run] using support k b
      | succ u ih =>
        intro i hi
        rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
        rfl
    exact f t _ (by unfold roof;omega)
  intro t l h
  rw [show (↑t-↑(QueueVeto.Generated.entry k):Int).toNat=t-QueueVeto.Generated.entry k by omega]
  conv => lhs;rw [show t=QueueVeto.Generated.entry k+(t-QueueVeto.Generated.entry k) by omega,
    run_add]
  exact light_cone fun i u _ => atEntry k b i (by rw [position,ray];omega)

theorem positive : Onset (fires (QueueVeto.Generated.start k false)) (date k+206) := by
  obtain ⟨l,p⟩ := (QueueVeto.Generated.panel k false).fire (polarity k false)
  exact Vertical.first (prior k false) l p fun i u => launched k false _ _ (by omega)

theorem negative (t : Nat) : ¬fires (QueueVeto.Generated.start k true) t := by
  apply Vertical.never (prior k true) _ _ t
  · rw [idle,restored];exact (QueueVeto.Generated.panel k true).1
  rw [idle,restored]
  exact ((QueueVeto.Generated.panel k true).block (polarity k true)).1

theorem detects (n : Nat) :
    (∃ t, fires (encoding.row (input b n)) t) ↔
      Halts CTS.next CTS.halted (QueueVeto.Generated.first (input b n)) := by
  rw [correct,installed,response]
  cases b
  · exact iff_of_true ⟨_,(positive _).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => negative _ t h) (by decide)

end Generated
end Rule30.Coupler.Vertical
