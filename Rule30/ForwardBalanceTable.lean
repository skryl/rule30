import Rule30.ForwardBalanceTableC

namespace Rule30.ForwardBalance

/- Independent kernel checks for gap classes 24 through 31. -/
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem checked24 : ∀ u, Works 24 u := by unfold Works; decide +kernel
theorem checked25 : ∀ u, Works 25 u := by unfold Works; decide +kernel
theorem checked26 : ∀ u, Works 26 u := by unfold Works; decide +kernel
theorem checked27 : ∀ u, Works 27 u := by unfold Works; decide +kernel
theorem checked28 : ∀ u, Works 28 u := by unfold Works; decide +kernel
theorem checked29 : ∀ u, Works 29 u := by unfold Works; decide +kernel
theorem checked30 : ∀ u, Works 30 u := by unfold Works; decide +kernel
theorem checked31 : ∀ u, Works 31 u := by unfold Works; decide +kernel

theorem verified (p : Fin 32) (u : Fin 16) : Works p u := by
  match p with
  | ⟨0,_⟩ => exact checked0 u
  | ⟨1,_⟩ => exact checked1 u
  | ⟨2,_⟩ => exact checked2 u
  | ⟨3,_⟩ => exact checked3 u
  | ⟨4,_⟩ => exact checked4 u
  | ⟨5,_⟩ => exact checked5 u
  | ⟨6,_⟩ => exact checked6 u
  | ⟨7,_⟩ => exact checked7 u
  | ⟨8,_⟩ => exact checked8 u
  | ⟨9,_⟩ => exact checked9 u
  | ⟨10,_⟩ => exact checked10 u
  | ⟨11,_⟩ => exact checked11 u
  | ⟨12,_⟩ => exact checked12 u
  | ⟨13,_⟩ => exact checked13 u
  | ⟨14,_⟩ => exact checked14 u
  | ⟨15,_⟩ => exact checked15 u
  | ⟨16,_⟩ => exact checked16 u
  | ⟨17,_⟩ => exact checked17 u
  | ⟨18,_⟩ => exact checked18 u
  | ⟨19,_⟩ => exact checked19 u
  | ⟨20,_⟩ => exact checked20 u
  | ⟨21,_⟩ => exact checked21 u
  | ⟨22,_⟩ => exact checked22 u
  | ⟨23,_⟩ => exact checked23 u
  | ⟨24,_⟩ => exact checked24 u
  | ⟨25,_⟩ => exact checked25 u
  | ⟨26,_⟩ => exact checked26 u
  | ⟨27,_⟩ => exact checked27 u
  | ⟨28,_⟩ => exact checked28 u
  | ⟨29,_⟩ => exact checked29 u
  | ⟨30,_⟩ => exact checked30 u
  | ⟨31,_⟩ => exact checked31 u

  | ⟨n+32,_⟩ => omega

end Rule30.ForwardBalance
